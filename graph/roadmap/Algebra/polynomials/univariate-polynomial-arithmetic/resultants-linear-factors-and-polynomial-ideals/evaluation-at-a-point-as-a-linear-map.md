# Evaluation at a point as a linear map on polynomials

Let $R$ be a semiring with identity, not necessarily commutative, and let $r\in R$. For a [polynomial](../polynomial-ring.md) $p=\sum_i c_iX^i$ in $R[X]$ write $p(r)=\sum_i c_i r^i$ for its value at $r$, with the coefficients on the left of the powers.

Let $R$ act on $R[X]$ by multiplying every coefficient on the left, and on itself by left multiplication. Then the map $R[X]\to R$, $p\mapsto p(r)$, is an $R$-[linear map](../../../modules/linear-map.md): for all $p,q\in R[X]$ and $c\in R$,

$$
(p+q)(r)=p(r)+q(r),\qquad (cp)(r)=c\,p(r).
$$

## Sources

- Pinned Mathlib: [Polynomial.leval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/SMul.lean#L64 "Polynomial.leval"), with [Polynomial.eval_eq_sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L255 "Polynomial.eval_eq_sum") for the formula in the coefficients.
