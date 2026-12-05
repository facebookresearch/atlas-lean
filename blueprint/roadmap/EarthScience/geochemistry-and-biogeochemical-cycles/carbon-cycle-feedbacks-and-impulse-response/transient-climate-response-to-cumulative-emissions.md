# Transient climate response to cumulative carbon emissions (TCRE) factorization

The ratio of transient warming to cumulative carbon emissions factorizes into the product of warming per unit atmospheric carbon and the cumulative airborne fraction, and under logarithmic radiative forcing its marginal value is constant on an interval if and only if marginal airborne retention is proportional to atmospheric carbon.

Let $I > 0$ be cumulative anthropogenic carbon emissions producing atmospheric carbon anomaly $\Delta C_A = C_A - C_0 > 0$ ($C_0 > 0$) and transient global-mean temperature anomaly $\Delta T$. Define the **Transient Climate Response to Cumulative Carbon Emissions (TCRE)** by $\mathrm{TCRE} = \Delta T / I$.

**Exact Matthews factorization.** Whenever $\Delta C_A > 0$ and $I > 0$,

$$
\mathrm{TCRE} = \frac{\Delta T}{I} = \frac{\Delta T}{\Delta C_A} \cdot \frac{\Delta C_A}{I} = \mathrm{CCR}_{\mathrm{atm}} \cdot \mathrm{AF},
$$

where $\mathrm{CCR}_{\mathrm{atm}} = \Delta T / \Delta C_A$ is the warming per unit atmospheric carbon anomaly and $\mathrm{AF} = \Delta C_A / I$ is the [cumulative airborne fraction](cumulative-emissions-and-airborne-fraction.md).

**Marginal TCRE under logarithmic forcing and constant climate resistance.** Suppose transient warming obeys the linear climate-resistance relation $\Delta T = \Delta F / \rho_{\mathrm{eff}}$ (where $\rho_{\mathrm{eff}} = \lambda + \kappa > 0$ combines radiative feedback $\lambda$ and ocean heat uptake efficiency $\kappa$) with logarithmic $\mathrm{CO}_2$ radiative forcing $\Delta F = \alpha_F \ln(C_A / C_0)$ ($\alpha_F > 0$), and $C_A(I) > 0$ is differentiable on an emission interval $J$. Then

$$
\frac{d(\Delta T)}{dI} = \frac{\alpha_F}{\rho_{\mathrm{eff}}\,C_A(I)}\,\frac{dC_A}{dI}.
$$

Consequently, the marginal TCRE $d(\Delta T)/dI$ is constant on $J$ (equal to a constant $k > 0$) if and only if the marginal airborne fraction satisfies $\frac{dC_A}{dI} = \frac{k\,\rho_{\mathrm{eff}}}{\alpha_F}\,C_A(I)$ on $J$.

Physically, weakening oceanic buffering via the [increasing Revelle factor](revelle-factor-carbonate-approximation-and-saturation.md) and positive [climate–carbon feedback gain](friedlingstein-climate-carbon-feedback-gain.md) increases $dC_A/dI$ as $C_A$ grows, partially compensating the $1/C_A$ radiative saturation.

## Depends on

- [Bounds and asymptotic airborne fraction under multi-reservoir impulse response](cumulative-emissions-and-airborne-fraction.md)
- [Carbonate-alkalinity Revelle approximation and ocean carbon-uptake saturation](revelle-factor-carbonate-approximation-and-saturation.md)
- [Friedlingstein linear climate–carbon feedback decomposition and gain](friedlingstein-climate-carbon-feedback-gain.md)

## Proof depends on

- [Bounds and asymptotic airborne fraction under multi-reservoir impulse response](cumulative-emissions-and-airborne-fraction.md)

## Sources

- H. D. Matthews, N. P. Gillett, P. A. Stott, and K. Zickfeld, *The proportionality of global warming to cumulative carbon emissions*, Nature 459 (2009), 829–832, [DOI:10.1038/nature08047](https://doi.org/10.1038/nature08047).
- J. M. Gregory and P. M. Forster, *Transient climate response estimated from radiative forcing and observed temperature change*, J. Geophys. Res. Atmos. 113(D23) (2008), [DOI:10.1029/2008JD010405](https://doi.org/10.1029/2008JD010405).
- A. H. MacDougall, *The transient response to cumulative CO2 emissions: a review*, Curr. Clim. Change Rep. 2(1) (2016), 39–47, [DOI:10.1007/s40641-015-0030-6](https://doi.org/10.1007/s40641-015-0030-6).
