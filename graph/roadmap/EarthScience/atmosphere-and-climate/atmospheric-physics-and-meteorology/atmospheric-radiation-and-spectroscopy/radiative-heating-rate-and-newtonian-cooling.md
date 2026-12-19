# Atmospheric radiative heating rate and Newtonian cooling timescale

**Theorem.** In a hydrostatic plane-parallel atmosphere the radiative heating rate is $-(\rho c_p)^{-1}\,\partial F_{\mathrm{net}}/\partial z = (g/c_p)\,\partial F_{\mathrm{net}}/\partial p$; if, as an approximation, heating depends only on local temperature with negative slope, it linearizes to Newtonian cooling $\partial T'/\partial t = -T'/\tau_{\mathrm{rad}}$.

Let $F_{\mathrm{net}}(z, t) = F^{\uparrow} - F^{\downarrow}$ be the net upward radiative flux, the difference of the [two-stream fluxes](../../radiative-convective-equilibrium/schwarzschild-two-stream-equations.md), continuously differentiable in $z$. Let the air have density $\rho(z) > 0$, constant specific heat at constant pressure $c_p > 0$, and receive no heating other than radiation. Assume hydrostatic balance $\partial p/\partial z = -\rho g$ with $g > 0$, where $\rho = p/(R_d T)$ is the [ideal-gas density](../../potential-temperature-and-poisson-s-relation/ideal-gas-density.md).

**Heating rate.** Energy conservation for a thin layer of unit horizontal area at constant pressure gives

$$
\rho c_p \left(\frac{\partial T}{\partial t}\right)_{\mathrm{rad}} = -\frac{\partial F_{\mathrm{net}}}{\partial z}, \qquad\text{so}\qquad \left(\frac{\partial T}{\partial t}\right)_{\mathrm{rad}} = \frac{g}{c_p}\,\frac{\partial F_{\mathrm{net}}}{\partial p},
$$

by $dz = -dp/(\rho g)$. Flux convergence ($\partial F_{\mathrm{net}}/\partial z < 0$) warms the layer.

**Newtonian cooling (local approximation).** Radiative heating at one level generally depends on temperatures at all levels, so the following is an approximation, not a consequence of linearizing nonlocal transfer. Suppose the heating rate at a level is a differentiable function $Q(T)$ of the local temperature, with radiative equilibrium $Q(T_e) = 0$ at $T_e > 0$ and slope $Q'(T_e) < 0$. Define $\tau_{\mathrm{rad}} = -1/Q'(T_e) > 0$ and $T' = T - T_e$. Then $\partial T'/\partial t = -T'/\tau_{\mathrm{rad}} + o(T')$, and the linearized equation has solution $T'(t) = T'(0)\,e^{-t/\tau_{\mathrm{rad}}}$.

**Thin grey layer.** Take a layer of pressure thickness $\Delta p > 0$ and grey emissivity $\epsilon \in (0, 1]$, small enough that the layer is optically thin, emitting $\epsilon\sigma T^4$ upward and downward ($\sigma > 0$) while absorbing a fixed incoming flux. This flux model gives $(\Delta p/g)\,c_p\,\partial T/\partial t = \text{const} - 2\epsilon\sigma T^4$, so $Q'(T_e) = -8 g\epsilon\sigma T_e^3/(c_p\Delta p) < 0$ and

$$
\tau_{\mathrm{rad}} = \frac{c_p\,\Delta p}{8\,g\,\epsilon\,\sigma\,T_e^3}.
$$

## Depends on

- [Two-stream grey Schwarzschild equations for a planetary atmosphere](../../radiative-convective-equilibrium/schwarzschild-two-stream-equations.md)
- [Density from the ideal-gas law](../../potential-temperature-and-poisson-s-relation/ideal-gas-density.md)

## Proof depends on

- [Two-stream grey Schwarzschild equations for a planetary atmosphere](../../radiative-convective-equilibrium/schwarzschild-two-stream-equations.md)

## Sources

- G. W. Petty, A First Course in Atmospheric Radiation, 2nd ed., Sundog Publishing (2006), Section 10.4.1
- D. G. Andrews, An Introduction to Atmospheric Physics, 2nd ed., Cambridge University Press (2010), Section 3.6, [DOI:10.1017/CBO9780511800788](https://doi.org/10.1017/CBO9780511800788)
