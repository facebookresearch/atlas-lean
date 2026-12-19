# Translation normal form for a single fixed point

Write $\widehat{\mathbb C}=\mathbb C\cup\{\infty\}$. Let $T$ be a Möbius transformation with exactly one fixed point on $\widehat{\mathbb C}$, counting distinct points rather than their multiplicities. There exist a Möbius change of coordinates $H$ and a complex number $t\ne0$ for which

$$
(H\circ T\circ H^{-1})(w)=w+t
$$

on the finite plane, with the conjugated map fixing $\infty$. Here a Möbius transformation acts by an invertible complex two-by-two matrix on the complex projective line, and a fixed point is a point mapped to itself.

## Depends on

- [Projectivity and projective linear group](../../../../../Geometry/affine-and-projective-geometry/projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md): an invertible matrix acts projectively, and nonzero scalar multiples give the same map.
- [Moving a unique finite fixed point to infinity](moving-a-unique-finite-fixed-point-to-infinity.md)

## Proof depends on

- [A Möbius transformation is a bijection of the extended complex plane](../../../mobius-transformations/mobius-transformation-of-the-extended-plane.md): the value at infinity and the affine formula when it is fixed.
- [Matrix of a Möbius transformation on the projective line](../../../mobius-transformations/matrix-of-a-mobius-transformation-on-the-projective-line.md): infinity has coordinates $[1:0]$.
- [Finite fixed points of a Möbius transformation](finite-fixed-points-of-a-mobius-transformation.md): the finite fixed-point polynomial for the conjugate.

## Expansion

Prove the infinity case posed in Hitchman, §3.5, Exercise 5, for a transformation whose only fixed point is already $\infty$. Distinguish unequal diagonal entries from equal ones, and exclude the identity when checking that the translation parameter is nonzero.

## Sources

- Michael P. Hitchman, [*Geometry with an Introduction to Cosmic Topology*](https://mphitchman.com/geometry/frontmatter.html), 2018 edition, compiled October 2020, [§3.5, the one-fixed-point discussion after Example 3.5.11](https://mphitchman.com/geometry/section3-5.html#p-600) (finite fixed point and normal form), [Exercise 5](https://mphitchman.com/geometry/section3-5.html#exercise-71) (the case at infinity, assigned without a solution). The statement here excludes translation by zero.
- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 19 December 2026 (ISBN 978-0-6485736-0-9), chapter 6, [“Linear Fractional Transformations,” subsection “Classification of Möbius Transformations”](https://complex-analysis.com/content/linear_fractional_transformations.html#section4), item 2, “Transformations with one (double) fixed point,” the translation display. This web display is a statement, not a proof.

## Related topics

- [Parabolic Möbius transformations have zero discriminant](../parabolic-strictly-hyperbolic-and-elliptic-mobiu/is-parabolic-iff-discr-eq-zero.md): the discriminant convention here includes the identity, which is not a map with exactly one fixed point.
