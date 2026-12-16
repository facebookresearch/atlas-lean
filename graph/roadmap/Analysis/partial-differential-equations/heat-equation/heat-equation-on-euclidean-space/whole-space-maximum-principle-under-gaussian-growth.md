# Whole-space maximum principle under a one-sided Gaussian bound

Let $T>0$ and let $u:[0,T]\times\mathbb R^n\to\mathbb R$ be continuous, of class $C^{2,1}$ in the interior (twice in space and once in time). Assume $u_t-\tfrac12\Delta_x u\le0$ on $[0,T]\times\mathbb R^n$, with time derivatives at the ends understood from within the strip. Suppose there are finite constants $A,a$ such that

$$
u(t,x)\le A\exp(a|x|^2)\qquad(0<t<T,\ x\in\mathbb R^n).
$$

Taking suprema in the extended real line, the initial spatial supremum bounds the entire strip:

$$
\sup_{0\le t\le T,\ x\in\mathbb R^n}u(t,x)\le\sup_{y\in\mathbb R^n}u(0,y).
$$

## Depends on

- [Gaussian bounds on spatial growth](gaussian-bounds-on-spatial-growth.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Partial derivative](../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/supremum.md)

## Proof depends on

- [Weak maximum principle for second-order uniformly parabolic operators](../../weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/weak-maximum-principle-for-parabolic-operators.md)
- [The heat kernel solves the heat equation](../heat-kernel-has-deriv-at-time-eq-laplaci.md)

## Expansion

- Prove that for $\tau>0$ the function $\rho(t,x)=(\tau-t)^{-n/2}\exp\bigl(|x|^2/(2(\tau-t))\bigr)$ satisfies $\partial_t\rho=\tfrac12\Delta_x\rho$ on $[0,\tau)\times\mathbb R^n$ (Driver, 2003, §45.3, proof of Theorem 45.18, pp. 959–960).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, §45.3, Theorem 45.18, p. 959; proof and (45.10)–(45.11), pp. 959–961.

## Related topics

- [Weak maximum principle for the heat equation](../exists-mem-parabolic-boundary-is-max-on.md)
