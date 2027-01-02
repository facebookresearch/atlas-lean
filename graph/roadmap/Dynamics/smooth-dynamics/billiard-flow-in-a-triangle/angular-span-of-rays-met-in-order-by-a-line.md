# Angular span of rays met in order by a line

Let $v$ be a point of the Euclidean plane and let $L$ be a line not containing $v$. Let $x_1,\ldots,x_k$, with $k\ge 2$, be distinct points of $L$ in order along the line: for some $a\in L$, unit vector $d$ parallel to $L$ and real numbers $s_1<\cdots<s_k$, one has $x_i=a+s_i d$.

The rays from $v$ through these points satisfy

$$
\sum_{i=1}^{k-1}\angle x_i v x_{i+1}=\angle x_1 v x_k<\pi,
$$

where each angle is the smaller, unoriented angle in radians. In particular, if the angle between each two successive rays is $\alpha\in(0,\pi)$, then $(k-1)\alpha<\pi$.

## Depends on

- [The angle of three points](../../../Geometry/euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-at-a-point/the-angle-of-three-points.md)

## Proof depends on

- [The angle from the normalised inner product](../../../Geometry/euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-between-vectors/the-angle-from-the-normalised-inner-product.md), with values in $[0,\pi]$
- [Equality in the angular triangle inequality](../../../Geometry/euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/triangle-inequality-for-angles/equality-in-the-angular-triangle-inequality.md), for a nonzero intermediate displacement that is a convex combination of the two outer displacements
- [Straight angles characterise strict betweenness](../../../Geometry/euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-at-a-point/straight-angles-characterise-strict-betweenness.md), to exclude equality with $\pi$

## Informally uses

- [The principal real arctangent](../../../Analysis/special-functions/elementary-transcendental-functions/principal-real-arctangent/the-inverse-tangent-between-its-nearest-poles.md), for a choice of polar angles within one open semicircle
- [Strict increase of the real arctangent](../../../Physics/relativity-and-mathematical-physics/integrable-systems/yang-yang-action/strict-increase-of-arctangent.md), for the order of those angles

## Expansion

- Check the precise ordered-ray formulation against the wedge argument, including the order of the intersection points and the strict endpoint inequality.

## Sources

- For the classical wedge bound by unfolding: Serge Tabachnikov, *Geometry and Billiards*, Student Mathematical Library 30, American Mathematical Society, 2005, doi:10.1090/stml/030 (not read; unverified).
- For angle addition at an intermediate point and the strict upper bound for noncollinear points: Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `EuclideanGeometry.angle_add_angle_eq_of_sbtw` in `Mathlib/Geometry/Euclidean/Triangle.lean`, line 358, and `EuclideanGeometry.angle_lt_pi_of_not_collinear` in `Mathlib/Geometry/Euclidean/Angle/Unoriented/Affine.lean`, line 474.
