# A corrected recurrence for OEIS A395454

**Proof and Lean formalization by ChatGPT (AI assistant)**

For the zero-based rows of [A395454](https://oeis.org/A395454), let $P_n(t)=\sum_{k=0}^n T(n,k)t^k$. Then $P_0=1$, $P_1=0$, and for every $n\ge 2$,

$$
P_n=(n-1)(1+t)P_{n-1}+t(1-t)P'_{n-1}+2(n-1)tP_{n-2}.
$$

The printed multipliers use $n-2$ in place of $n-1$. At $n=2$ that gives zero, while $P_2=2t$. Numbering the initial row as row one restores the printed form.

## Proof by finite differences

Write $E(j,r)$ for the [second-order Eulerian numbers](https://oeis.org/A201637) and let

$$
D_n f=\sum_{j=0}^n(-1)^{n-j}\binom nj f(j),\qquad F(n,r)=D_n E(\cdot,r).
$$

Thus $T(n,k)=F(n,n-k)$ within the row. For $Sf(j)=f(j+1)$, Pascal's rule gives $D_{n+1}f=D_n(Sf)-D_nf$. Also $D_n(jf(j))=nD_{n-1}(Sf)$ for $n\ge1$, since $j\binom nj=n\binom{n-1}{j-1}$. Apply these identities to

$$
E(j+1,r+1)=(r+2)E(j,r+1)+(2j-r)E(j,r).
$$

Subtracting $F(n,r+1)$ after taking $D_n$ yields

$$
F(n+1,r+1)=(r+1)F(n,r+1)+(2n-r)F(n,r)+2nF(n-1,r).
$$

Set $r=n-k$ for $0\le k\le n$. This gives the coefficient of $t^k$ in the stated recurrence for $P_{n+1}$, with out-of-range entries set to zero. At $k=0$ the extra terms vanish since $E(j,r)=0$ for $r>j$. The top coefficient vanishes because $E(j,0)=1$ and positive differences of constants vanish. Higher coefficients vanish by the row bounds.

## Reproduce

With Lean 4.24.0 installed, run from this directory

```sh
lean -DwarningAsError=true A395454.lean
```

Only the Lean standard library is needed. The file represents polynomials by their zero-extended integer coefficient sequences. The theorem `A395454.polynomial_identity` uses row index $n+2$ with $n$ natural. The theorem `printed_false` checks the counterexample. The final four commands report axiom dependencies.

## Attribution and scope

Peter Luschny contributed the triangle. Per Alexandersson recorded the conjecture on June 27, 2026. The [earlier Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/40998) refuted the literal formula. The [Left to Solve review](https://lefttosolve.com/p/oeis-a395454) identified the index shift and tested small cases. This independent file proves the corrected statement for every row. No claim of priority, journal publication, or acceptance by that project is made.
