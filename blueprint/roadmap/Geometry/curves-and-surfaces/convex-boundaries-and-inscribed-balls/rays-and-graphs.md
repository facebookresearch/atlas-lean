# Parametrising a convex boundary from inside or from infinity

A point inside a compact solid provides directions indexed by the sphere. For an unbounded strictly convex solid, a direction in which it extends indefinitely plays a different role: projection along that direction gives coordinates on an open plane domain. Neither description says that the induced metric agrees with the metric of its parameter domain.

## Expansion

- If $o$ lies in the interior of a compact convex body $C$, each ray $o+t u$ with $u\in S^2$ meets $\partial C$ exactly once for $t>0$. Its intersection is the endpoint of an interval in $C$, not a choice between multiple visible sheets.
- For smooth boundary the ray is transverse at that endpoint: a supporting tangent plane cannot contain both the endpoint and the interior point $o$. Thus the radial distance $\rho(u)$ is positive and smooth, and $u\mapsto o+\rho(u)u$ is a diffeomorphism onto the boundary, with inverse given by the direction from $o$. No positive lower curvature bound is required.
- A noncompact closed convex solid in finite-dimensional Euclidean space has a recession ray. If a ray with direction $e$ lies in it, then every point of the solid can be translated any nonnegative distance in direction $e$ without leaving it. This follows by taking limits of chords to distant points of the ray.
- Suppose an unbounded strictly convex closed solid has a connected smooth boundary. Choose such an $e$ as the upward direction. A line parallel to $e$ that meets the boundary does so just once, and it is not tangent there: otherwise a ray would remain in a supporting plane. The boundary is a smooth convex graph over an open convex region $U\subseteq e^\perp$. At a finite boundary point of $U$ the height tends to $+\infty$. It is not necessary that $U$ be the whole plane.
- In particular a connected noncompact properly embedded boundaryless smooth surface with $K>0$ is diffeomorphic to $\mathbb R^2$. One way to get plane parameters for the previous convex graph $f$ is to use $\nabla(f+|\cdot|^2/2)$: its derivative is positive definite; after subtracting any linear function the potential has a unique minimum in $U$. The quadratic term controls escape to infinity, and the preceding blow-up controls a finite edge of $U$.
- Such a positive-curvature surface is contained, after a rigid motion, in a one-sided solid circular cone $z\geq m\sqrt{x^2+y^2}$ for some $m>0$. The apex and axis may be chosen for the surface. A cone containment is not a claim that the surface is itself ruled.

## Depends on

- [Local and global convex sides](convex-side.md)
- [The supporting affine approximation to a differentiable convex function](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)
- [Inverse function theorem for the coordinate map](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- [Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §12D, Theorems 12.14 and 12.16 and Exercises 12.15, 12.17–12.19, pp.108–109; semisolutions pp.197–198. The radial result concerns a smooth parametrisation, not an isometry to a round sphere.
