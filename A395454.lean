import Std
/- Proof and Lean formalization by ChatGPT (AI assistant).
   Triangle by Peter Luschny, conjecture by Per Alexandersson.
   The index correction was noted in the Left to Solve review of PR 40998.
   https://oeis.org/A395454 and https://lefttosolve.com/p/oeis-a395454 -/
/- OEIS A395454. Lean 4.24.0, standard library only.
   Rows are indexed from zero. All coefficients are integers. -/
namespace A395454
-- Signed Pascal triangle: coefficients of (x - 1)^n.
def W : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => -W n 0
  | n+1, j+1 => W n j - W n (j+1)

theorem outside (n j : Nat) (h : n < j) : W n j = 0 := by
  induction n generalizing j with
  | zero => cases j <;> first | omega | rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [W, ih j (by omega), ih (j+1) (by omega)]; rfl

abbrev SeqI := Nat → Int
def dot (n : Nat) (f : SeqI) : Nat → Int
  | 0 => W n 0 * f 0
  | k+1 => dot n f k + W n (k+1) * f (k+1)
def D (n : Nat) (f : SeqI) := dot n f n
def sh (f : SeqI) : SeqI := fun j => f (j+1)

theorem step (n : Nat) (f : SeqI) : D (n+1) f = D n (sh f) - D n f := by
  have aux (k : Nat) : dot (n+1) f (k+1) =
      dot n (sh f) k - dot n f (k+1) := by
    induction k with
    | zero => simp only [dot, W, sh]; grind
    | succ k ih =>
      rw [dot, ih, dot.eq_2 n (sh f) k, dot.eq_2 n f (k+1), W]
      unfold sh
      grind
  unfold D
  rw [aux, dot.eq_2 n f n, outside n (n+1) (by omega)]
  simp

theorem lin (n : Nat) (a b : Int) (f g : SeqI) :
    D n (fun j => a*f j + b*g j) = a*D n f + b*D n g := by
  have aux (k : Nat) : dot n (fun j => a*f j + b*g j) k =
      a*dot n f k + b*dot n g k := by
    induction k with
    | zero => simp only [dot]; grind
    | succ k ih => rw [dot, ih, dot.eq_2 n f k, dot.eq_2 n g k]; grind
  exact aux n

def J (f : SeqI) : SeqI := fun j => j * f j
theorem moment (n : Nat) (f : SeqI) :
    D (n+1) (J f) = (n+1 : Int) * D n (sh f) := by
  have e (g : SeqI) : sh (J g) = fun j => 1 * J (sh g) j + 1 * sh g j := by
    funext j
    simp [sh,J,Int.add_mul]
  induction n generalizing f with
  | zero => simp [D,dot,W,J,sh]
  | succ n ih =>
    rw [step, e, lin, ih, ih, step n (sh f)]
    simp only [Int.natCast_add, Int.natCast_one]
    grind

-- E r j is the second-order Eulerian number in row j, column r.
def E : Nat → Nat → Int
  | 0, _ => 1
  | _+1, 0 => 0
  | r+1, j+1 => (r+2 : Int)*E (r+1) j + (2*(j : Int)-r)*E r j
termination_by _ j => j

def F (n r : Nat) := D n (E r)

theorem reverse_step (n r : Nat) :
    F (n+2) (r+1) = (r+1 : Int)*F (n+1) (r+1) +
      (2*((n : Int)+1)-r)*F (n+1) r + 2*((n : Int)+1)*F n r := by
  have e : sh (E (r+1)) = fun j => (r+2 : Int)*E (r+1) j +
      1 * (2*J (E r) j + (-(r : Int))*E r j) := by
    funext j
    unfold sh J
    rw [E]
    grind
  unfold F
  rw [step, e, lin, lin, moment]
  have h := step n (E r)
  grind

theorem top (n : Nat) : F (n+1) 0 = 0 := by
  unfold F
  rw [step, show sh (E 0) = E 0 by funext j; simp [sh,E]]
  simp

theorem edge (n : Nat) : F (n+1) (n+1) = 0 := by
  have ez (j r : Nat) (h : j ≤ r) : E (r+1) j = 0 := by
    induction j generalizing r with
    | zero => rw [E]
    | succ j ih =>
      cases r with
      | zero => omega
      | succ r =>
        rw [E, ih (r+1) (by omega), ih r (by omega)]
        simp
  have aux (k : Nat) (h : k ≤ n) : dot (n+1) (E (n+1)) k = 0 := by
    induction k with
    | zero => rw [dot, E]; simp
    | succ k ih => rw [dot, ih (by omega), ez _ n h]; simp
  unfold F D
  rw [dot, aux n (by omega), E.eq_3 n n, ez n n (by omega)]
  -- E n n also vanishes for n positive.
  cases n with
  | zero => simp
  | succ n =>
    have diag (m : Nat) : E (m+1) (m+1) = 0 := by
      induction m with
      | zero => simp [E]
      | succ m ih => rw [E, ez (m+1) (m+1) (by omega), ih]; simp
    rw [diag]
    simp

def T (n k : Nat) : Int := if k ≤ n then F n (n-k) else 0
def prev (n : Nat) : SeqI
  | 0 => 0
  | k+1 => T n k

-- Coefficient of t^k in a(1+t)P_(n+1) + (t-t²)P'_(n+1) + 2atP_n.
def rhs (n k : Nat) (a : Int) : Int :=
  (a+k)*T (n+1) k + (a+1-k)*prev (n+1) k + 2*a*prev n k

theorem corrected (n k : Nat) : T (n+2) k = rhs n k (n+1) := by
  unfold rhs
  cases k with
  | zero => simp [T,prev,edge]
  | succ k =>
    simp only [prev]
    by_cases h : k ≤ n
    · have h1 : n+2-(k+1) = n-k+1 := by omega
      have h2 : n+1-k = n-k+1 := by omega
      have h3 : n+1-(k+1) = n-k := by omega
      simp only [T, if_pos (show k+1 ≤ n+2 by omega), if_pos h,
        if_pos (show k ≤ n+1 by omega), if_pos (show k+1 ≤ n+1 by omega), h1,h2,h3]
      rw [reverse_step]
      have hc : ((n-k : Nat) : Int) = (n : Int)-k := by omega
      rw [hc, Int.natCast_add, Int.natCast_one]
      grind
    · by_cases he : k = n+1
      · subst k
        simp [T,top,h]
      · simp only [T, if_neg (show ¬ k+1 ≤ n+2 by omega), if_neg h,
          if_neg (show ¬ k ≤ n+1 by omega), if_neg (show ¬ k+1 ≤ n+1 by omega)]
        simp

theorem printed_false : T 2 1 ≠ rhs 0 1 0 := by simp [rhs,prev,T,F,D,dot,W,E]

-- Ordinary binomial coefficients, defined by Pascal's rule.
def C : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, j+1 => C n j + C n (j+1)

theorem signed (n j : Nat) : W n j = (-1 : Int)^(n-j) * C n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [W,C]
  | succ n ih =>
    cases j with
    | zero =>
      rw [W, ih]
      have c : C n 0 = 1 := by cases n <;> rfl
      simp [C,c,Int.pow_succ]
    | succ j =>
      rw [W, C, ih, ih, Nat.succ_sub_succ_eq_sub]
      by_cases h : j < n
      · have e : n-j = n-(j+1)+1 := by omega
        rw [e, Int.pow_succ]
        grind
      · have e : n-(j+1) = 0 := by omega
        have z := outside n (j+1) (by omega)
        rw [ih,e] at z
        simp at z
        simp [z]

-- Coefficient sequences represent polynomials, extended by zeros.
def X (p : SeqI) : SeqI
  | 0 => 0
  | k+1 => p k
def deriv (p : SeqI) : SeqI := fun k => (k+1 : Int)*p (k+1)
def P (n : Nat) : SeqI := T n
theorem polynomial_identity (n : Nat) :
    P (n+2) = fun k =>
      (n+1 : Int)*(P (n+1) k + X (P (n+1)) k) +
      (X (deriv (P (n+1))) k - X (X (deriv (P (n+1)))) k) +
      2*(n+1 : Int)*X (P n) k := by
  funext k
  unfold P
  rw [corrected]
  unfold rhs
  match k with
  | 0 => simp [X,prev]
  | 1 => simp [X,prev,deriv]; grind
  | k+2 =>
    simp only [X,prev,deriv, Int.natCast_add, Int.natCast_one]
    grind

#print axioms signed
#print axioms corrected
#print axioms polynomial_identity
#print axioms printed_false
end A395454
