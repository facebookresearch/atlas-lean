# Inserting an exterior point into a pseudotriangulation

Let $S$ be a set of $n\ge 3$ points in the plane and let $x$ lie outside its convex hull, with no three points of $S\cup\{x\}$ collinear. Take a pseudotriangulation of $S$. Let $a,b$ be the endpoints of the chain of hull sides visible from $x$.

Adjoining the exterior pseudotriangle bounded by that chain and the segments $[x,a]$ and $[x,b]$ gives a pseudotriangulation of $S\cup\{x\}$. All old edges remain, and the only new edges are $[x,a]$ and $[x,b]$. The new vertex is pointed, and each old vertex is pointed after insertion if and only if it was pointed before insertion.

## Depends on

- [Pseudotriangulations of a planar point set](pseudotriangulations-of-a-planar-point-set.md)
- [The exterior pseudotriangle of a convex hull](exterior-pseudotriangle-of-a-convex-hull.md)

## Proof depends on

- [Plane graph of a pseudotriangulation](plane-graph-of-a-pseudotriangulation.md)

## Expansion

Verify the covering and vertex conditions along the shared chain. Check the new hull vertices $a,b,x$ separately from the old vertices whose incident edges stay unchanged.

## Sources

Derived here from the exterior pseudotriangle construction.
