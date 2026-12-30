# Recovering the original map by evaluation at the unit tensor

Let $R\to S$ be a map of commutative semirings with identity and $I$ an additive monoid with decidable equality. Let $A=\bigoplus_{i\in I}A_i$ be a graded $R$-algebra and $B=\bigoplus_{i\in I}B_i$ a graded $S$-algebra; both are unital and may be noncommutative. Use on $B$ the $R$-algebra structure compatible with $R\to S\to B$. On extending scalars in $A$, degree $i$ is the $S$-span of $1\otimes A_i$; on restricting scalars in $B$, the subsets $B_i$ do not change.

Let $h:S\otimes_R A\to B$ be a graded $S$-algebra homomorphism. Its inverse image under the [scalar-extension bijection](universal-property.md) is the graded $R$-algebra map with values

$$a\longmapsto h(1_S\otimes a)\qquad(a\in A).$$

The inverse here is that of the correspondence between sets of maps, not an inverse to $h$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (8.22), p. 53, for restricting a map out of a tensor product along a factor map in ordinary commutative algebras.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [GradedAlgHom.liftEquiv_symm_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/TensorProduct.lean#L139 "GradedAlgHom.liftEquiv_symm_apply").
