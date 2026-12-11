# Lyapunov potential functional for the 1D diffusive energy-balance model

The autonomous one-dimensional diffusive Budyko–Sellers energy-balance model is a gradient flow for a Ginzburg–Landau-type climate potential functional, so the functional decreases monotonically along every smooth trajectory and rules out nonconstant time-periodic climate oscillations.

Let $C, D, Q, A, B > 0$, let $s \in C([-1, 1])$ be positive, and let $a \in C([-1, 1] \times \mathbb{R}, [0, 1])$ be a continuous coalbedo function. For any profile $T \in C^2([-1, 1])$ satisfying the polar no-flux condition, define the climate potential functional

$$
\mathcal{F}[T] = \int_{-1}^{1} \left[\frac{D}{2}(1 - x^2)\left(\frac{\partial T}{\partial x}\right)^2 + \frac{B}{2}T^2 + A\,T - Q\,s(x)\int_0^{T(x)} a(x, u)\,du\right] dx.
$$

Suppose $T \in C^{2,1}([-1, 1] \times [0, t_1])$ is a classical solution of the [one-dimensional diffusive Budyko–Sellers model](one-dimensional-diffusive-budyko-sellers-ebm.md) with polar no-flux boundary conditions. Then $\mathcal{F}[T(\cdot, t)]$ is differentiable on $(0, t_1)$ and satisfies the exact dissipation identity

$$
\frac{d}{dt}\mathcal{F}[T(\cdot, t)] = -C \int_{-1}^{1} \left(\frac{\partial T}{\partial t}(x, t)\right)^2 dx \le 0,
$$

with equality at time $t$ if and only if $\partial_t T(\cdot, t) \equiv 0$ (a steady state). In particular, the autonomous diffusive energy-balance model admits no nonconstant time-periodic classical solution, generalizing the pointwise [quadratic energy decay](../stability-of-nonlinear-climate-feedback/quadratic-energy-decay-about-reference.md) of scalar models.

## Depends on

- [One-dimensional diffusive Budyko–Sellers energy-balance model](one-dimensional-diffusive-budyko-sellers-ebm.md)
- [Pointwise decay of the quadratic energy about a reference value](../stability-of-nonlinear-climate-feedback/quadratic-energy-decay-about-reference.md)

## Proof depends on

- [One-dimensional diffusive Budyko–Sellers energy-balance model](one-dimensional-diffusive-budyko-sellers-ebm.md)
- [Pointwise decay of the quadratic energy about a reference value](../stability-of-nonlinear-climate-feedback/quadratic-energy-decay-about-reference.md)

## Sources

- G. R. North, R. F. Cahalan, and J. A. Coakley Jr., *Energy balance climate models*, Rev. Geophys. 19(1) (1981), 91–121, Section 4, [DOI:10.1029/RG019i001p00091](https://doi.org/10.1029/RG019i001p00091).
- M. Ghil, *Climate stability for a Sellers-type model*, J. Atmos. Sci. 33(1) (1976), 3–20, [DOI:10.1175/1520-0469(1976)033<0003:CSFAST>2.0.CO;2](https://doi.org/10.1175/1520-0469(1976)033<0003:CSFAST>2.0.CO;2).
- G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017), Section 7.4, [DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844).
