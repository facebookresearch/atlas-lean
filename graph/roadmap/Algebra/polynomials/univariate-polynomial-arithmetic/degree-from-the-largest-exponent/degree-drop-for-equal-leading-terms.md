# Degree drop for equal leading terms

Let $R$ be a ring with identity, not necessarily commutative. Suppose $P,Q\in R[X]$ satisfy $P\ne 0$, $\deg P=\deg Q$ and $\operatorname{lc}(P)=\operatorname{lc}(Q)$, where $\operatorname{lc}$ denotes the leading coefficient. Then

$$
\deg(P-Q)<\deg P.
$$

Here $\deg 0=\bot$ is below every natural number, so the conclusion includes $P=Q$.

## Sources

- Mathlib, [`Polynomial.degree_sub_lt_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L537 "Polynomial.degree_sub_lt_left").
