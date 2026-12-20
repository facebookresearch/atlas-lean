# The scalar and operator components of a unitization

Let $A$ be a possibly nonunital normed ring with a compatible normed space structure over a nontrivially normed field $K$. The split multiplication map of the unitization sends a pair $(r,a)$ to $(r,rI+L_a)$, where $I$ is the identity on $A$ and $L_a$ is continuous left multiplication by $a$. Here $r\in K$, $a\in A$, $I$ is the identity operator (not an assumed multiplicative identity of $A$), and $L_a(x)=ax$.

## Idea

The scalar component is retained separately. The operator component records how the formal scalar-plus-algebra element acts by multiplication on the old algebra.

## Statements

- [The split multiplication map on a scalar–algebra pair](the-split-multiplication-map-on-a-scalar-algebra.md) (`Unitization.splitMul_apply`)

## In Mathlib

- [The additive product description for the ℓ¹ norm convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/UnitizationL1.lean#L39 "WithLp.unitization_addEquiv_prod") (`Analysis/Normed/Algebra/UnitizationL1`)
- [Computing the operator norm of right multiplication in a regular normed algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/Unitization.lean#L35 "ContinuousLinearMap.opNorm_mul_flip_apply") (`Analysis/CStarAlgebra/Unitization`)
