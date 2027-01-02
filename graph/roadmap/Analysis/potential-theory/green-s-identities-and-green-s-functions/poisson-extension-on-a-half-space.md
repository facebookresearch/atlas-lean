# Poisson extension of bounded continuous data on a half-space

Let $H=\mathbb R^{n-1}\times(0,\infty)$ and let $f:\partial H\to\mathbb R$ be bounded and continuous. Using the Poisson kernel $K_H$ and surface measure $dS$ on $\partial H$, set

$$
u(x)=\int_{\partial H}K_H(x,y)f(y)\,dS(y),\qquad x\in H.
$$

Then $u$ is harmonic in $H$. As $t\downarrow0$, the functions $x'\mapsto u(x',t)$ converge to $x'\mapsto f(x',0)$ uniformly on each compact subset of $\mathbb R^{n-1}$.

## Depends on

- [Green's function and Poisson kernel of a half-space](green-and-poisson-kernels-of-a-half-space.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bounded functions](../../partial-differential-equations/singularity-formation-for-the-euler-equations/is-bounded-fun.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Compact subsets of $\mathbb R^{n-1}$](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Uniform limits of continuous functions are continuous](../../../Topology/uniform-spaces/uniform-limit-theorem.md) — uniform convergence along a filter, here restricted to each compact set.

## Proof depends on

- [Representation formula with a harmonic correction](representation-with-a-harmonic-correction.md)
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Unit mass of horizontal Poisson kernel slices for $n\ge 2$](../harmonic-extension-to-a-half-space/fourier-transform-of-a-poisson-kernel-slice.md)
- [Surface measure on the unit sphere as a cone measure for $n\ge 2$](../../../MeasureTheory/haar-measure/surface-measure-of-the-unit-sphere-as-a-cone-measure.md)
- [Total sphere measure in terms of unit ball volume](../../../MeasureTheory/haar-measure/total-mass-of-the-sphere-measure-of-a-haar-measure.md)
- [Volume of the Euclidean unit ball in terms of the gamma function](../../../Geometry/discrete-geometry/packings-and-coverings/euclidean-sphere-packings/high-dimensional-sphere-packing/admissible-functions-and-fourier-bounds/volume-real-ball-eq-unit-ball-volume.md)
- [Gamma function recurrence at $n/2$](../../special-functions/gamma-function/gamma-function-recurrence.md)
- [Integrability under a global norm bound](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-by-global-norm-comparison/a-global-big-o-bound-preserves-integrability.md)
- [Change of variables under translations and dilations](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Triangle inequality for the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Uniform continuity of the boundary data on compact neighborhoods](../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)

## Expansion

- Harmonicity in $x\in H$ of the normal derivative $-\partial_{\nu_y}G_H(x,y)$ for each fixed $y\in\partial H$ (Driver, pp. 919–921) (not read; unverified).
- Integrable majorants in $y$, locally uniform in $x\in H$, for the first and second $x$-derivatives of $K_H(x,y)f(y)$ with bounded continuous $f$.
- Uniform convergence on compact sets for the approximate identity acting on bounded continuous data (Driver, Theorem 42.13(3), p. 889) (not read; unverified).

## Related topics

- [Decay of bounded harmonic extensions of Schwartz data in a half-space](../harmonic-extension-to-a-half-space/exists-abs-le-inv-one-add-abs-of-harmoni.md) — decay for Schwartz boundary data in a three-dimensional half-space.

## Sources

- Bruce K. Driver, *Analysis Tools with Applications*, part 2, UC San Diego, June 9, 2003, §43.3, proof of Theorem 43.31, normalization on pp. 919–920 and harmonic extension and boundary convergence at equation (43.36), p. 921; §42.1, Theorem 42.13(3), p. 889 (not read; unverified).
