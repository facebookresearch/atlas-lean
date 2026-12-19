# Scalar extension of graded algebras

Let $R\to S$ be a map of commutative semirings with identity and $I$ an additive monoid with decidable equality. Let $A=\bigoplus_{i\in I}A_i$ be a graded $R$-algebra and $B=\bigoplus_{i\in I}B_i$ a graded $S$-algebra; both are unital and may be noncommutative. Use on $B$ the $R$-algebra structure compatible with $R\to S\to B$. On extending scalars in $A$, degree $i$ is the $S$-span of $1\otimes A_i$; on restricting scalars in $B$, the subsets $B_i$ do not change.

Extension and restriction give the following bijection

$$\operatorname{Hom}_{R,\mathrm{gr}}(A,B)\ \simeq\ \operatorname{Hom}_{S,\mathrm{gr}}(S\otimes_R A,B),$$

where both sets consist of algebra maps preserving each degree. It sends $f$ to the unique graded $S$-algebra map satisfying $s\otimes a\mapsto s\cdot f(a)$. The inverse composes $h$ with the [canonical map to the scalar extension](canonical-map-to-the-base-change.md), giving $a\mapsto h(1\otimes a)$.

## Idea

A graded map out of the scalar extension is determined by its values on the elements $1\otimes a$. The grading transports because each extended component is spanned over the new scalars by the original component.

## Statements

- [The universal property of scalar extension for graded algebra maps](universal-property.md)
- [Degree-preserving algebra homomorphisms](degree-preserving-algebra-homomorphisms.md) — specifies the two sets of morphisms in the correspondence.
- [Homogeneous components after extending the scalars](components-after-extending-scalars.md) — defines the grading on the source of the extended map.
- [The new scalars lie in degree zero](scalars-in-degree-zero.md) — explains why scalar multiplication preserves the degree.
- [The canonical graded map into the scalar extension](canonical-map-to-the-base-change.md) — gives the inclusion used for restriction.
- [The extended map on a pure tensor](extension-on-pure-tensors.md) — evaluates the forward map on generators.
- [Recovering the original map by evaluation at the unit tensor](restriction-at-one.md) — computes the inverse on the original algebra.

## Sources

- D. Murfet, [*Graded Rings and Modules*](https://therisingsea.org/notes/GradedModules.pdf), 16 May 2006, Definition 1, p. 1, and §6, equation (2), pp. 10–11, for the commutative-ring and graded-module background.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (8.8), p. 49, and (8.22), p. 53, on extending scalars in modules and mapping from tensor products of ordinary commutative algebras.
