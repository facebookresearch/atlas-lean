# Radiative-equilibrium profile and surface temperature jump in a two-stream Eddington atmosphere

In pure radiative equilibrium of a finite-depth two-stream grey planetary atmosphere above an absorbing surface, the fourth power of temperature increases linearly with optical depth and exhibits an exact positive discontinuity at the ground.

Let $\tau_0 > 0$, $\sigma > 0$, and $F_0 > 0$, and define the planetary effective emission temperature $T_e = (F_0/\sigma)^{1/4} > 0$, where $F_0 = (1 - \alpha)S/4$ for [global mean solar input](../global-mean-solar-input/global-mean-solar-input-eq.md) $S/4$ and albedo $\alpha \in [0, 1)$. Suppose $I^+, I^- \in C^1([0, \tau_0])$, $T : [0, \tau_0] \to (0, \infty)$, and $T_s > 0$ satisfy the [two-stream grey Schwarzschild equations](schwarzschild-two-stream-equations.md) in radiative equilibrium ($d(I^+ - I^-)/d\tau = 0$ on $[0, \tau_0]$) with $I^-(0) = 0$ and $I^+(\tau_0) = \sigma T_s^4 = F_0 + I^-(\tau_0)$.

Then for every $\tau \in [0, \tau_0]$,

$$
I^+(\tau) = \frac{F_0}{2}(2 + \tau), \qquad I^-(\tau) = \frac{F_0}{2}\tau, \qquad \sigma T(\tau)^4 = \frac{F_0}{2}(1 + \tau).
$$

Equivalently, in terms of the vertical optical depth $\tau_v = \frac{2}{3}\tau \in [0, \tau_{v,0}]$ of the two-stream Eddington closure ($D = 3/2$),

$$
T(\tau_v)^4 = \frac{T_e^4}{2}\left(1 + \frac{3}{2}\tau_v\right), \qquad T(0) = 2^{-1/4} T_e, \qquad T_s^4 = T_e^4\left(1 + \frac{3}{4}\tau_{v,0}\right).
$$

Moreover, the planetary surface is strictly warmer than the air immediately above it, with the optical-depth-independent radiative flux jump

$$
\sigma T_s^4 - \sigma T(\tau_{v,0})^4 = \frac{F_0}{2} > 0.
$$

In contrast to a semi-infinite stellar atmosphere without a solid ground (cf. the [stellar Eddington profile](../../../Physics/astrophysics/radiation-and-observation/gray-atmosphere-in-the-eddington-approximation.md)), the finite-depth solid lower boundary forces this surface temperature jump and drives convective instability near the ground.

## Depends on

- [Two-stream grey Schwarzschild equations for a planetary atmosphere](schwarzschild-two-stream-equations.md)
- [Global mean solar input is a quarter of the solar constant](../global-mean-solar-input/global-mean-solar-input-eq.md)

## Proof depends on

- [Two-stream grey Schwarzschild equations for a planetary atmosphere](schwarzschild-two-stream-equations.md)

## Sources

- R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press (2010), Section 4.3, [DOI:10.1017/CBO9780511780783](https://doi.org/10.1017/CBO9780511780783).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 18.5, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- R. M. Goody and Y. L. Yung, *Atmospheric Radiation: Theoretical Basis*, 2nd ed., Oxford University Press (1989), Section 9.2, [DOI:10.1093/oso/9780195051346.001.0001](https://doi.org/10.1093/oso/9780195051346.001.0001).
