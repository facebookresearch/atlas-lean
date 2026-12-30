# Uniqueness for the heat equation under a Gaussian growth bound

For a prescribed continuous $f:\mathbb R^n\to\mathbb R$, consider functions $u:[0,\infty)\times\mathbb R^n\to\mathbb R$ continuous up to time zero and once continuously differentiable in time and twice continuously differentiable in space for $t>0$. The classical initial value problem is

$$
\partial_t u=\Delta_x u\quad(t>0,\ x\in\mathbb R^n),\qquad u(0,x)=f(x).
$$

Prescribing $f$ determines at most one solution among those with at most Gaussian growth in space: for each solution there are constants $C,a>0$ such that $|u(t,x)|\le C\exp(a|x|^2)$ for sufficiently large $|x|$, uniformly in time.

## Depends on

- [Gaussian bounds on spatial growth](gaussian-bounds-on-spatial-growth.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Laplacian of a difference](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/laplacian-as-a-sum-of-second-derivatives/laplacian-of-a-difference.md), for the spatial slices of two solutions.
- [Upper bound for a continuous image of a compact set](../../../../../Topology/ordered-topological-spaces/upper-bound-for-a-continuous-image-of-a-compact-set.md), for the absolute difference on a compact space-time cylinder.
- [Weak maximum principle for the heat equation](../exists-mem-parabolic-boundary-is-max-on.md), for bounded cylinders.

## Expansion

- The growing Gaussian barrier for $\partial_t-\Delta_x$ on a short time strip.
- Whole-space comparison with zero initial data on finite time intervals under the Gaussian growth bound.

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis lecture notes, June 18, 2014, §5.1, initial value problem (5.2), p. 127; §5.1.4, uniqueness criterion in the paragraph before Example 5.7, p. 133.

## Related topics

- [Whole-space maximum principle under a one-sided Gaussian bound](whole-space-maximum-principle-under-gaussian-growth.md)
- [Uniqueness of the Gaussian heat solution in the exponential-growth class](../eq-heat-solution-of-exp-growth.md)
- [Uniqueness for the heat equation on a bounded domain](../eq-on-of-heat-equation.md)
