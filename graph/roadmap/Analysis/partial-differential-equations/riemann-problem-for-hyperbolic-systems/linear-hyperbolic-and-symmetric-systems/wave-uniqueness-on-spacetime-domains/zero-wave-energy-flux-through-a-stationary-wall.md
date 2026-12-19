# Zero wave-energy flux through a stationary wall

Let $D\subseteq\mathbb R^n$ be a spatial domain with smooth boundary and let $c>0$. Fix a center $y\in\mathbb R^n$ and a time $\tau>0$. Consider the part of the backward wave cone inside the domain:

$$0<t<\tau,\qquad x\in D,\qquad \|x-y\|<c(\tau-t).$$

Let $u$ be a real classical solution of $u_{tt}-c^2\Delta_xu=0$ there, extending to a twice continuously differentiable function on an open neighborhood of the closure of the clipped cone. Suppose $u=u_t=0$ at $t=0$ for $x\in D$ with $\|x-y\|<c\tau$. At each point of the stationary wall $x\in\partial D$ inside the positive-time cone, assume either $u=0$ or $\partial_{n_D}u=0$, where $n_D$ is the spatial outward unit normal.

Write $W$ for this part of the wall:

$$W=\{(t,x):0<t<\tau,\ x\in\partial D,\ \|x-y\|<c(\tau-t)\}.$$

The outward wave-energy flux density vanishes pointwise on the stationary wall:

$$-c^2 u_t(t,x)\,\partial_{n_D}u(t,x)=0\qquad\text{for every }(t,x)\in W.$$

Consequently the full wall contributes zero to the energy balance:

$$\int_W -c^2 u_t\,\partial_{n_D}u\,d\sigma=0,$$

where $d\sigma$ is Euclidean surface measure in spacetime.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplace–Beltrami operator](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): use the Euclidean metric in the spatial variables.
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Surface measure on the boundary](../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): use dimension $d=n+1$ and restrict the boundary measure to $W$.

## Proof depends on

- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md): at fixed $x$ the normal derivative is the scalar product of the continuous spatial gradient with the fixed vector $n_D(x)$.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): if the normal derivative is nonzero, its preimage of $\mathbb R\setminus\{0\}$ contains an open time interval about that point of the wall.
- [Fermat's theorem at a local minimum](../../../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md): the wall alternative forces $u(\cdot,x)=0$ on this interval, so its time derivative vanishes there.
- [Integral of a constant](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md): integrate the resulting constant zero function on $W$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=302), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §9.2.4, Theorem 9.2.4(c) and its proof, printed p. 292, for the pointwise wall condition and the vanishing wall integral. The flux uses the local energy law (9.2.2), p. 289, with stationary outward normal $(0,n_D)$.
- Mathlib, [`ContinuousAt.eventually_ne`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Separation/Basic.lean#L746-L748) for local nonvanishing and [`MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Set.lean#L353-L355) for integrating a function zero throughout the wall.
