# The canonical graded map into the scalar extension

Let $R\to S$ be a unital homomorphism of commutative semirings. Let $I$ be an additive monoid with decidable equality and let $A$ be a unital $R$-algebra, not necessarily commutative, with an internal grading $A=\bigoplus_{i\in I}A_i$ by $R$-submodules. Give $S\otimes_R A$ its extended grading: its piece of degree $i$ is the $S$-span of $1\otimes A_i$. Regard each piece as an $R$-submodule by restricting scalars. There is a graded $R$-algebra homomorphism

$$A\longrightarrow S\otimes_R A,\qquad a\longmapsto 1_S\otimes a.$$

In particular it sends a homogeneous element into the component with the same index. This construction is a map, not a claim that $A$ embeds into the tensor product.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (8.22), p. 53, for the canonical factor maps for ordinary commutative algebras. The degree-preserving version with a possibly noncommutative algebra is the pinned construction.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [GradedAlgHom.includeRight](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/TensorProduct.lean#L149 "GradedAlgHom.includeRight").
