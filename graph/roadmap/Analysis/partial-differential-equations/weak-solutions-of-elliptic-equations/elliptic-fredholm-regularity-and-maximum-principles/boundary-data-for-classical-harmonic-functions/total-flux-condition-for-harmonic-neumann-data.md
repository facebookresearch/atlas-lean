# Total flux condition for harmonic Neumann data

Let $\Omega\subset\mathbb R^n$, $n\ge1$, be a bounded open set with smooth boundary. Suppose $u$ is real and harmonic in $\Omega$, with $u$ and its derivatives through order two continuous up to the boundary. Write $\nu$ for the outward unit normal. If the prescribed boundary function $h$ satisfies $\nabla u\cdot\nu=h$ on $\partial\Omega$, then

$$
\int_{\partial\Omega}h\,dS=0,
$$

where $dS$ denotes surface measure. A datum with nonzero integral therefore cannot be the outward normal derivative of such a solution.

## Depends on

- [Has Smooth Boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Is Harmonic On](../../../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Is Outward Unit Normal](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): take the time-independent field; this is the boundary trace of the spatial derivative in the outward direction.
- [Surface measure on the boundary](../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Stokes’ theorem for a smooth manifold with boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): use the Euclidean Gauss–Green specialization on the compact closure with its outward-first boundary orientation. For the gradient field $F=\nabla u$, contracting Euclidean volume with $F$ gives a $C^1$ flux form. Its exterior derivative is $(\operatorname{div} F)\,dx=(\Delta u)\,dx$; its oriented boundary integral is $\int_{\partial\Omega}F\cdot\nu\,dS$. Thus the prescribed flux integrates to the integral of zero. In dimension one the boundary integral is the signed endpoint sum.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§4.3, pp. 101–102](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=104) (bounded open set, smooth boundary and classical regularity up to the boundary); [Definition 4.1, p. 97](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=100) (harmonicity).
- Kinnunen, [§4.3, Remark 4.14(1), p. 106](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=109) (necessary condition on the prescribed Neumann datum); [§4.1, Theorem 4.2 and Theorem 4.5(3), pp. 98–99](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=101) (outward orientation and the flux identity).
