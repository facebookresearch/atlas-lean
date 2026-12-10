# Two-stream grey Schwarzschild equations for a planetary atmosphere

The two-stream grey Schwarzschild equations govern upward and downward longwave radiative fluxes $I^+(\tau)$ and $I^-(\tau)$ in a plane-parallel nonscattering atmosphere of finite total optical depth $\tau_0 > 0$ above a solid absorbing surface.

Let $\tau \in [0, \tau_0]$ be the downward-increasing longwave flux optical depth, with $\tau = 0$ at the top of the atmosphere and $\tau = \tau_0$ at the planetary surface, scaled by a constant diffusivity factor $D > 0$ from vertical [optical depth](../optical-depth-and-transmission/optical-depth.md). Let $\sigma > 0$ be the Stefan–Boltzmann constant, let $T : [0, \tau_0] \to (0, \infty)$ be the atmospheric temperature profile with blackbody flux $B(\tau) = \sigma T(\tau)^4$ from the [Lambertian blackbody flux law](../stefan-boltzmann-flux-of-a-lambertian-surface/integrated-blackbody-flux-eq.md), and let $T_s > 0$ be the surface temperature with $B_s = \sigma T_s^4$.

A pair of continuously differentiable flux profiles $I^+, I^- \in C^1([0, \tau_0])$ satisfies the **two-stream grey Schwarzschild equations** if, for all $\tau \in [0, \tau_0]$,

$$
\frac{dI^+}{d\tau} = I^+ - B, \qquad \frac{dI^-}{d\tau} = -I^- + B,
$$

with net upward longwave flux $F(\tau) = I^+(\tau) - I^-(\tau)$ and radiative heating condition $dF/d\tau = 0$ in pure radiative equilibrium. For a planet transparent to incoming solar radiation with absorbed solar flux $F_0 > 0$ deposited at the surface and zero downward longwave radiation from space, the boundary conditions are

$$
I^-(0) = 0, \qquad I^+(\tau_0) = B_s, \qquad B_s = F_0 + I^-(\tau_0).
$$

In the **two-stream Eddington approximation**, the vertical optical depth $\tau_v \in [0, \tau_{v,0}]$ is scaled by $D = 3/2$ so that $\tau = \frac{3}{2}\tau_v$, matching the Eddington closure $K = J/3$ and the top-of-atmosphere boundary condition $J(0) = 2H(0)$ for the angular moments of intensity.

## Depends on

- [Optical depth of an absorbing layer](../optical-depth-and-transmission/optical-depth.md)
- [Hemispheric integration of Lambertian intensity gives σT⁴](../stefan-boltzmann-flux-of-a-lambertian-surface/integrated-blackbody-flux-eq.md)
- [Explicit solution of the nonscattering transfer equation](../radiative-transfer-without-scattering/explicit-form.md)

## Proof depends on

None.

## Sources

- R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press (2010), Section 4.3, [DOI:10.1017/CBO9780511780783](https://doi.org/10.1017/CBO9780511780783).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 18.5 and Chapter 18 Appendix B, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- K. N. Liou, *An Introduction to Atmospheric Radiation*, 2nd ed., Academic Press (2002), Section 1.4, [ScienceDirect](https://www.sciencedirect.com/book/9780124514515/an-introduction-to-atmospheric-radiation).
