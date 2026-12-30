# Dupuit–Boussinesq equation for a moving water table

Consider incompressible groundwater in a homogeneous, isotropic, unconfined aquifer above a horizontal impermeable base. Let $x\in U$ be horizontal position in an open set $U\subseteq\mathbb R^2$, and $t$ time in an open interval $I$. Let $h(x,t)>0$ measure water-table elevation relative to the base. Assume $h$ has continuous spatial derivatives through order two and a continuous time derivative on $U\times I$.

Write $K>0$ for the constant saturated hydraulic conductivity and $S_y>0$ for the constant specific yield: a water-table rise $\Delta h$ stores an additional volume $S_y\Delta h$ per unit of horizontal area. Use the Dupuit approximation for small surface slopes: the flow is taken to be horizontal with hydraulic head $h$ throughout each saturated column. Take the depth-integrated [Darcy flux](../../../../Physics/fluid-mechanics/flow-in-porous-media/darcy-law-with-intrinsic-permeability-and-hydraulic-head.md) to be $\mathbf Q=-Kh\nabla_x h$.

If there are no sources or sinks and the local water balance is $S_y\partial_t h+\nabla_x\cdot\mathbf Q=0$, then the water table obeys

$$
S_y\,\partial_t h=K\,\nabla_x\cdot(h\nabla_x h)
\qquad\text{on }U\times I.
$$

The gradient and divergence act only on the two horizontal coordinates.

## Depends on

- [Darcy's law with intrinsic permeability and hydraulic head](../../../../Physics/fluid-mechanics/flow-in-porous-media/darcy-law-with-intrinsic-permeability-and-hydraulic-head.md)
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Divergence of a vector field](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)

## Proof depends on

- [Fréchet derivative under a constant scalar action](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/constant-action.md)

## Sources

- M. L. Kavvas, T. Tu, A. Ercan and J. Polsinelli, [*Fractional governing equations of transient groundwater flow in unconfined aquifers with multi-fractional dimensions in fractional time*](https://esd.copernicus.org/articles/11/1/2020/esd-11-1-2020.pdf), Earth System Dynamics 11 (2020), §2, pp. 3–5, (3), (7)–(8) and (16) for the geometry, storage and balance; §3, p. 5, (18) and (20) for the discharge; §4, p. 6, (23) for the ordinary, integer-order equation. This is the classical interior form with both directional conductivities equal to the same constant $K$ and the source term $q_v$ set to zero.
