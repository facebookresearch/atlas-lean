# Homogeneous components after extending the scalars

Let $R\to S$ be a unital homomorphism of commutative semirings. Let $I$ be an additive monoid with decidable equality and let $A$ be a unital $R$-algebra, not necessarily commutative, with an internal grading $A=\bigoplus_{i\in I}A_i$ by $R$-submodules. In $S\otimes_R A$ set

$$C_i=\operatorname{span}_S\{1\otimes a:a\in A_i\}.$$

Then $(C_i)_{i\in I}$ makes $S\otimes_R A$ an internally graded $S$-algebra. Thus every element has a unique finite decomposition into components, the unit lies in $C_0$, and a product of elements of $C_i$ and $C_j$, in that order, lies in $C_{i+j}$. The $S$-coefficients do not change the degree; no flatness of $S$ over $R$ is assumed.

## Sources

- D. Murfet, [*Graded Rings and Modules*](https://therisingsea.org/notes/GradedModules.pdf), 16 May 2006, §6, formula (2) and its verification, pp. 10–11, for the grading on a tensor product of integer-graded modules over a commutative graded ring. The arbitrary-monoid-graded semiring algebra structure here is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [GradedAlgebra.baseChange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/TensorProduct.lean#L37 "GradedAlgebra.baseChange").
