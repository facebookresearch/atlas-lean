# Detecting the zero polynomial by Hasse derivatives at one point

Let $R$ be a unital semiring. Fix one element $r\in R$ and a polynomial $f\in R[X]$. If $(D_k f)(r)=0$ for every nonnegative integer $k$, including $k=0$, then $f$ is the zero polynomial.

The evaluation point is the same for every order. The conclusion concerns the polynomial itself, not just the function it induces on $R$.

## Sources

- Felix Fontein, [*The Hasse derivative*](https://math.fontein.de/2009/08/12/the-hasse-derivative/), 12 August 2009, Theorem, assertion 7 (identity theorem), for a ring. The pinned result gives the implication for a unital semiring. (not read; unverified)
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.eq_zero_of_hasseDeriv_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Taylor.lean#L113 "Polynomial.eq_zero_of_hasseDeriv_eq_zero").
