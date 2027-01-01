# Existence of a pointed pseudotriangulation

Every set $S$ of $n\ge 3$ points in the plane with no three collinear admits a pseudotriangulation pointed at every vertex.

One construction orders the points by increasing first coordinate, breaking ties by increasing second coordinate. Start with the triangle on the first three points. For each subsequent point, adjoin the single pseudotriangle between that point and the visible chain of the current convex hull. This gives a pointed pseudotriangulation of every prefix of length at least three.

## Depends on

- [Pseudotriangulations of a planar point set](pseudotriangulations-of-a-planar-point-set.md)
- [The exterior pseudotriangle of a convex hull](exterior-pseudotriangle-of-a-convex-hull.md)

## Proof depends on

- [Inserting an exterior point into a pseudotriangulation](inserting-an-exterior-point-into-a-pseudotriangulation.md)
- [Convex hull of a finite planar point set](../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)

## Expansion

For this known existence result, check pointedness of the initial triangle and prove that each successive point lies outside the preceding hull, including when first coordinates tie. Verify that insertion preserves pointedness at every step.

## Sources

The left-to-right construction is derived here.
