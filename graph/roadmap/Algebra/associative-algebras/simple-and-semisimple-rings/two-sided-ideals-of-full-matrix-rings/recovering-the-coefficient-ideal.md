# Any fixed entry recovers the coefficient ideal

Let $R$ be a ring with identity, not necessarily associative. Let $S$ be finite and nonempty with decidable equality. Given a two-sided ideal $J$ of $M_S(R)$, let $I$ be its corresponding two-sided ideal of $R$ under the entrywise matrix-ideal bijection. For **each fixed pair** $i,j\in S$, the underlying set of $I$ is

$$\{a\in R : B_{ij}=a\text{ for some }B\in J\}.$$

One does not take a union over all positions. The matrix $B$ may vary with $a$ and with the chosen position; the set recovered is the same at every position.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TwoSidedIdeal.coe_equivMatrix_symm_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Ideal.lean#L289 "TwoSidedIdeal.coe_equivMatrix_symm_apply").
