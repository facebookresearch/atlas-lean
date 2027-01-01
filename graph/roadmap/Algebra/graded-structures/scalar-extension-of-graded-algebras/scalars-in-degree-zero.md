# The new scalars lie in degree zero

Let $R\to S$ be a unital homomorphism of commutative semirings. Let $I$ be an additive monoid with decidable equality and let $A$ be a unital $R$-algebra, not necessarily commutative, with an internal grading $A=\bigoplus_{i\in I}A_i$ by $R$-submodules. Write $C_0$ for the $S$-span of the elements $1\otimes a$ with $a\in A_0$ in $S\otimes_R A$. The graded algebra structure gives a scalar map $S\to C_0$. For every $s\in S$, the image of this scalar in the ambient algebra is

$$S\longrightarrow C_0\hookrightarrow S\otimes_R A,\qquad s\longmapsto s\otimes 1_A.$$

This identifies the value of the map; it does not say that all of $C_0$ comes from $S$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (8.22), p. 53, for the map from the first factor of the tensor product of ordinary commutative algebras. Its factorization through degree zero in the graded setting is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [GradedAlgebra.coe_algebraMap_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/TensorProduct.lean#L52 "GradedAlgebra.coe_algebraMap_apply").
