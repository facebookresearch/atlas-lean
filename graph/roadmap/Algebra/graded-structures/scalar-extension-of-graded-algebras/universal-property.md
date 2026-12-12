# The universal property of scalar extension for graded algebra maps

Let $R\to S$ be a map of commutative semirings with identity and $I$ an additive monoid with decidable equality. Let $A=\bigoplus_{i\in I}A_i$ be a graded $R$-algebra and $B=\bigoplus_{i\in I}B_i$ a graded $S$-algebra; both are unital and may be noncommutative. Use on $B$ the $R$-algebra structure compatible with $R\to S\to B$. On extending scalars in $A$, degree $i$ is the $S$-span of $1\otimes A_i$; on restricting scalars in $B$, the subsets $B_i$ do not change.

There is a bijection

$$\operatorname{Hom}_{R,\mathrm{gr}}(A,B)\ \simeq\ \operatorname{Hom}_{S,\mathrm{gr}}(S\otimes_R A,B),$$

where both sets consist of algebra maps preserving each degree. The map on the left is $R$-linear into the restricted target; the extended map on the right is $S$-linear.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (8.22), p. 53, for the coproduct description of algebra maps out of an ungraded tensor product of commutative algebras. The graded bijection under the stated semiring hypotheses is from Mathlib.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [GradedAlgHom.liftEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/TensorProduct.lean#L120 "GradedAlgHom.liftEquiv").
