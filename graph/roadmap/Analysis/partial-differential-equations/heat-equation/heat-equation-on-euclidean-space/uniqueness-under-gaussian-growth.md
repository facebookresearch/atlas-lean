# Uniqueness for the heat equation under a Gaussian growth bound

For a prescribed continuous $f:\mathbb R^n\to\mathbb R$, consider functions $u:[0,\infty)\times\mathbb R^n\to\mathbb R$ continuous up to time zero and once continuously differentiable in time and twice continuously differentiable in space for $t>0$. The classical initial value problem is

$$
\partial_t u=\Delta_x u\quad(t>0,\ x\in\mathbb R^n),\qquad u(0,x)=f(x).
$$

Prescribing $f$ determines at most one solution among those with at most Gaussian growth in space: for each solution there are constants $C,a>0$ such that $|u(t,x)|\le C\exp(a|x|^2)$ for sufficiently large $|x|$, uniformly in time.

## Depends on

- [Gaussian bounds on spatial growth](gaussian-bounds-on-spatial-growth.md)
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [The class $C^{2,1}(\overline{\Omega}\times(0,\infty))$](../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/is-c21.md)

## Expansion

Identify the proof prerequisites for the whole-space growth criterion that Hunter cites to reference [9] in §5.1.4 (p. 133) without a proof there.

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis lecture notes, June 18, 2014, §5.1, initial value problem (5.2), p. 127; §5.1.4, uniqueness criterion in the paragraph before Example 5.7, p. 133.

## Related topics

- [Whole-space maximum principle under a one-sided Gaussian bound](whole-space-maximum-principle-under-gaussian-growth.md)
- [Uniqueness of the Gaussian heat solution in the exponential-growth class](../eq-heat-solution-of-exp-growth.md)
- [Uniqueness for the heat equation on a bounded domain](../eq-on-of-heat-equation.md)
