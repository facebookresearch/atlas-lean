# Smooth terminal trace of a bounded backward heat solution

Let $n\ge 1$ and suppose $u:\mathbb R^n\times(-\infty,0]\to\mathbb R$ is bounded and continuous. Suppose it is $C^1$ in time and $C^2$ in space for $t<0$ and solves $u_t=\Delta_xu$ there, where $\Delta_x$ is the sum of the second spatial coordinate derivatives. Put $g(x)=u(x,0)$. For every $T>0$ and $x\in\mathbb R^n$,

$$
g(x)=\frac{1}{(4\pi T)^{n/2}}\int_{\mathbb R^n}
\exp\!\left(-\frac{\lVert x-y\rVert^2}{4T}\right)u(y,-T)\,dy,
$$

where $dy$ denotes Lebesgue volume. In particular $g\in C^\infty(\mathbb R^n)$: a continuous terminal datum that is not smooth cannot arise from such a solution.

## Depends on

- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Classical time derivative](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Partial derivative along a coordinate axis](../../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Fundamental solution of the heat equation](../../heat-kernel.md)
- [Heat convolution](../../heat-convolution.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Initial trace of heat convolution for data of Gaussian growth](../../heat-equation-on-euclidean-space/initial-trace-for-gaussian-growth-data.md)
- [The heat convolution solves the heat equation](../../heat-convolution-satisfies-heat-equation.md)
- [Uniqueness for the heat equation under a Gaussian growth bound](../../heat-equation-on-euclidean-space/uniqueness-under-gaussian-growth.md)
- [The heat convolution is smooth at positive time](../../heat-convolution-smooth.md)
- [Time translation of a backward heat solution to a forward slab](time-translation-of-a-backward-heat-solution-to-a-forward-slab.md)

## Expansion


The time-translation lemma supplies a bounded forward solution on $0\le s\le T$ with initial value $u(\cdot,-T)$. It remains to attach the comparison with the heat convolution of this slice on $0<s<T$, using Gaussian-growth uniqueness, and the passage to $s=T$ by continuity of the shifted solution and the convolution. At that endpoint the convolution is evaluated at the positive time $T$, where the existing smoothness result applies.

## Related topics

- [Uniqueness for the heat equation under a Gaussian growth bound](../../heat-equation-on-euclidean-space/uniqueness-under-gaussian-growth.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§5.5, Remark 5.20(3), pp. 162–163](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=165) (negative-time problem, representation from time $-T$ and necessary smoothness of the terminal values).
- Kinnunen, [§5.2, (5.2), p. 150](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=153) (normalization of the heat kernel for positive elapsed time; the use for an earlier bounded solution slice is in Remark 5.20(3)).
