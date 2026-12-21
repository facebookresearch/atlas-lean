# Translation normal form for a single fixed point

Write $\widehat{\mathbb C}=\mathbb C\cup\{\infty\}$. Let $T$ be a Möbius transformation with exactly one fixed point on $\widehat{\mathbb C}$, counting distinct points rather than their multiplicities. There exist a Möbius change of coordinates $H$ and a complex number $t\ne0$ for which

$$
(H\circ T\circ H^{-1})(w)=w+t
$$

on the finite plane, with the conjugated map fixing $\infty$. Here a Möbius transformation acts by an invertible complex two-by-two matrix on the complex projective line, and a fixed point is a point mapped to itself.

## Depends on

- [Projectivity and projective linear group](../../../../../Geometry/affine-and-projective-geometry/projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md): an invertible matrix acts projectively, and nonzero scalar multiples give the same map.

## Proof depends on

- [Map of projective spaces induced by a semilinear map](../../../../../Geometry/affine-and-projective-geometry/projective-transformations-and-cross-ratio/map-of-projective-spaces-induced-by-a-semilinear-map.md): fixing $[1:0]$ forces the lower-left matrix entry to vanish.
- [Existence and uniqueness of a projectivity on projective frames](../../../../../Geometry/affine-and-projective-geometry/projective-transformations-and-cross-ratio/fundamental-theorem-of-projective-frames.md): a projective change of coordinate can send the unique fixed point to infinity.
- [Finite fixed points of a Möbius transformation](finite-fixed-points-of-a-mobius-transformation.md): for an affine map fixing infinity the finite fixed-point equation detects any additional fixed point.

## Expansion

Attach a proof of the translation normal form stated in chapter 6, “Classification of Möbius Transformations,” item 2; moving the unique fixed point to infinity and reducing to an affine map is a proof route, not an argument supplied in that item.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 6, [“Linear Fractional Transformations,” subsection “Classification of Möbius Transformations”](https://complex-analysis.com/content/linear_fractional_transformations.html#section4), item 2, “Transformations with one (double) fixed point,” the translation display.

## Related topics

- [Parabolic Möbius transformations have zero discriminant](../parabolic-strictly-hyperbolic-and-elliptic-mobiu/is-parabolic-iff-discr-eq-zero.md): the discriminant convention here includes the identity, which is not a map with exactly one fixed point.
