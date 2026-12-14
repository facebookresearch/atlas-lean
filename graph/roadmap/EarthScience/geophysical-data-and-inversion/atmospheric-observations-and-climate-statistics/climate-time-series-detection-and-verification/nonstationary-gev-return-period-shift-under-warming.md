# Nonstationary GEV return-level and return-period shift under climate warming

In a GEV model of annual maxima whose location shifts by $\delta = \mu_1\Delta T > 0$ while scale $\sigma > 0$ and shape $\xi$ stay fixed, every $T$-year return level ($T > 1$) rises by exactly $\delta$, and for every threshold in the open baseline support the return period strictly shortens, with ratio $T_{\mathrm{base}}/T_{\mathrm{warm}} = \mathrm{PR}(u)$.

**Setting.** In a fixed climate at global warming level $\Delta T$, annual maxima are independent across years with the [GEV distribution function](../../../../Probability/distributions/distribution-functions/extreme-value-distributions/gev-types.md) $G(y; \mu, \sigma, \xi) = G_\xi((y - \mu)/\sigma)$, where $\sigma > 0$ and $\xi \in \mathbb{R}$ do not depend on $\Delta T$ and $\mu(\Delta T) = \mu_0 + \mu_1\Delta T$. The warming considered has $\delta = \mu_1\Delta T > 0$, and is held fixed (this is a comparison of two stationary climates, not a time-varying hazard). Following the linked convention, $G = 0$ at and below a finite lower endpoint ($\xi > 0$) and $G = 1$ at and above a finite upper endpoint ($\xi < 0$). For a threshold $u$ write $T(u) = 1/(1 - G(u))$ for the return period in years, taken to be $+\infty$ when $G(u) = 1$ (no exceedance is possible).

**Theorem.**

**1. Return levels shift by $\delta$.** For every $T > 1$, the [GEV return level](../../../../Probability/distributions/distribution-functions/extreme-value-distributions/gev-return-level.md) satisfies

$$
z_T(\mu_0 + \delta) = z_T(\mu_0) + \delta .
$$

**2. Return periods contract.** For every threshold $u$ with $0 < G(u; \mu_0, \sigma, \xi) < 1$,

$$
T_{\mathrm{warm}}(u) = \frac{1}{1 - G(u; \mu_0 + \delta, \sigma, \xi)} < \frac{1}{1 - G(u; \mu_0, \sigma, \xi)} = T_{\mathrm{base}}(u), \qquad \frac{T_{\mathrm{base}}(u)}{T_{\mathrm{warm}}(u)} = \mathrm{PR}(u) > 1 ,
$$

where $\mathrm{PR}(u)$ is the [probability ratio](extreme-event-attribution-probability-ratio-and-far.md) of the event $\{\text{annual maximum} > u\}$, warmed over baseline exceedance probability.

**Proof.** (1) On the linked page the return level is $\mu$ plus $\sigma$ times a quantity depending only on $\xi$ and $T$, so changing $\mu$ by $\delta$ changes $z_T$ by $\delta$. (2) Location is a pure shift: $G(u; \mu_0 + \delta, \sigma, \xi) = G(u - \delta; \mu_0, \sigma, \xi)$. The baseline $G$ is strictly increasing where its values lie strictly between $0$ and $1$ and constant outside. Since $G(u) < 1$, the point $u - \delta$ also lies where $G < 1$, so $T_{\mathrm{warm}}(u)$ is finite; since $G(u) > 0$, $u$ is above any lower endpoint, and in every case $G(u - \delta) < G(u)$. The warmed exceedance probability $1 - G(u - \delta)$ therefore exceeds the baseline one, and the ratio of return periods is the ratio of these probabilities.

**Boundary cases.** At or below the baseline climate's finite lower endpoint both return periods equal $1$ year (between the baseline and warmed lower endpoints only the warmed one does). For $\xi < 0$ thresholds at or above the warmed upper endpoint $\mu_0 + \delta - \sigma/\xi$ are never exceeded, so their return period is $+\infty$ in both climates; for example $\xi = -1$, $\mu_0 = 0$, $\sigma = 1$, $\delta = 1$ and $u = 2$. Changes in $\sigma$ or $\xi$ with warming, and uncertainty in fitted parameters, are outside this statement.

## Depends on

- [Extreme-event attribution: Probability Ratio and Fraction of Attributable Risk](extreme-event-attribution-probability-ratio-and-far.md)
- [Computing a return level from a GEV block model](../../../../Probability/distributions/distribution-functions/extreme-value-distributions/gev-return-level.md)
- [Three types of normalized maxima](../../../../Probability/distributions/distribution-functions/extreme-value-distributions/gev-types.md)

## Proof depends on

- [Computing a return level from a GEV block model](../../../../Probability/distributions/distribution-functions/extreme-value-distributions/gev-return-level.md)
- [Three types of normalized maxima](../../../../Probability/distributions/distribution-functions/extreme-value-distributions/gev-types.md)

## Sources

- S. Coles, An Introduction to Statistical Modeling of Extreme Values, Springer (2001), Chapter 6, [DOI:10.1007/978-1-4471-3675-0](https://doi.org/10.1007/978-1-4471-3675-0)
- S. Philip, S. Kew, G. J. van Oldenborgh, et al., A protocol for probabilistic extreme event attribution analyses, Adv. Stat. Clim. Meteorol. Oceanogr. 6 (2020), 177–203, [DOI:10.5194/ascmo-6-177-2020](https://doi.org/10.5194/ascmo-6-177-2020)
