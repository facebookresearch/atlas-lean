# Absolute Global Warming Potential (AGWP) and Global Warming Potential (GWP)

The absolute global warming potential of a gas is defined as the time-integrated radiative forcing over a horizon from a unit-mass emission pulse, and its global warming potential as the ratio of that integral to the one for carbon dioxide; both have closed forms for an exponentially decaying gas against a multi-exponential carbon-dioxide response.

Let $H > 0$ be the time horizon. For an emitted species $x$, let $A_x > 0$ be its radiative efficiency per unit mass of atmospheric burden ($\mathrm{W\,m^{-2}\,kg^{-1}}$), taken constant (small perturbations about a fixed background), and $R_x : [0, \infty) \to [0, 1]$ the fraction of a unit-mass pulse emitted at $t = 0$ that remains airborne at time $t$, continuous with $R_x(0) = 1$. The radiative forcing after a pulse of mass $E$ is then $E A_x R_x(t)$.

**Definitions.** The absolute global warming potential and the global warming potential of $x$ over horizon $H$ are defined by

$$
\mathrm{AGWP}_x(H) = \int_0^H A_x\,R_x(t)\,dt, \qquad \mathrm{GWP}_x(H) = \frac{\mathrm{AGWP}_x(H)}{\mathrm{AGWP}_{\mathrm{CO_2}}(H)},
$$

in $\mathrm{W\,m^{-2}\,yr\,kg^{-1}}$ and dimensionless, respectively, with $H$, $t$ and the lifetimes all measured in years. For carbon dioxide, $R_{\mathrm{CO_2}} = G$ is the [linear multi-reservoir impulse response](../../../geochemistry-and-biogeochemical-cycles/carbon-cycle-feedbacks-and-impulse-response/multi-reservoir-carbon-impulse-response.md) $G(t) = a_0 + \sum_{i=1}^{m} a_i e^{-t/\tau_i}$ with $a_0 \ge 0$, $a_i > 0$, $a_0 + \sum_i a_i = 1$ and $0 < \tau_1 < \dots < \tau_m$.

**Closed forms.** Integrating term by term,

$$
\mathrm{AGWP}_{\mathrm{CO_2}}(H) = A_{\mathrm{CO_2}}\left[a_0 H + \sum_{i=1}^{m} a_i\tau_i\bigl(1 - e^{-H/\tau_i}\bigr)\right] > 0,
$$

which is strictly positive for every $H > 0$, so the GWP denominator never vanishes. For a gas removed with a single lifetime $\tau_x > 0$, $R_x(t) = e^{-t/\tau_x}$, and

$$
\mathrm{GWP}_x(H) = \frac{A_x\,\tau_x\bigl(1 - e^{-H/\tau_x}\bigr)}{A_{\mathrm{CO_2}}\Bigl[a_0 H + \sum_{i=1}^{m} a_i\tau_i\bigl(1 - e^{-H/\tau_i}\bigr)\Bigr]} .
$$

Two limits follow: $\mathrm{GWP}_x(H) \to A_x/A_{\mathrm{CO_2}}$ as $H \to 0^+$ (both integrands equal their radiative efficiencies at $t = 0$), and, if $a_0 > 0$, $\mathrm{GWP}_x(H) \to 0$ as $H \to \infty$, since the numerator is bounded by $A_x\tau_x$ while the denominator grows linearly. The value of a GWP is therefore a choice of horizon as much as a property of the gas. For the observed long-tailed carbon-dioxide response ($a_0 > 0$ and long $\tau_m$), short-lived species have much larger 20-year than 100-year values; this is empirical, not a consequence of the definition, since for an impulse response without a persistent fraction the ordering can reverse.

Scope: the definition integrates forcing, not temperature, and treats a pulse; indirect effects (for example methane's influence on ozone and stratospheric water vapour, or the carbon dioxide produced by its oxidation) and climate–carbon feedbacks enter only if added to $A_x$ or $R_x$. Shine discusses why a single horizon-dependent ratio is an imperfect basis for comparing short- and long-lived gases; temperature-based alternatives are on the [GTP and GWP-star](global-temperature-change-potential-and-gwp-star.md) page.

## Depends on

- [Linear multi-reservoir carbon-cycle impulse response function](../../../geochemistry-and-biogeochemical-cycles/carbon-cycle-feedbacks-and-impulse-response/multi-reservoir-carbon-impulse-response.md)
- [Instantaneous, stratospheric-adjusted, and effective radiative forcing](radiative-forcing-instantaneous-adjusted-and-effective.md)

## Proof depends on

- [Linear multi-reservoir carbon-cycle impulse response function](../../../geochemistry-and-biogeochemical-cycles/carbon-cycle-feedbacks-and-impulse-response/multi-reservoir-carbon-impulse-response.md)

## Sources

- K. P. Shine, The global warming potential—the need for an interdisciplinary retrial, Climatic Change 96 (2009), 467–472, [DOI:10.1007/s10584-009-9647-6](https://doi.org/10.1007/s10584-009-9647-6)
- P. Forster, T. Storelvmo, K. Armour, et al., IPCC AR6 WG1 Chapter 7 (2021), Section 7.6.1, [DOI:10.1017/9781009157896.009](https://doi.org/10.1017/9781009157896.009)
