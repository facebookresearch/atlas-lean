# Temperature trajectories under net-zero CO2 versus net-zero GWP100-weighted GHG emissions

In the GWP* accounting of Cain et al. and Lynch et al., with warming equal to TCRE times cumulative warming-equivalent emissions, constant methane emissions with net-zero $\mathrm{CO_2}$ warm at rate $s\,\mathrm{TCRE}\,\mathrm{GWP}_HE_{\mathrm{CH_4}}$, while a net-zero $\mathrm{GWP}_H$-weighted balance cools at rate $r\,\mathrm{TCRE}\,\mathrm{GWP}_HE_{\mathrm{CH_4}}$.

**Setting.** Cain et al. (2019, Eq. (1)), used by Lynch et al. (2020, Eq. (2)), define the $\mathrm{CO_2}$ warming-equivalent emissions of a short-lived pollutant in a given year as

$$
E_{\mathrm{CO_2we}}=\mathrm{GWP}_H\Bigl[r\,\frac{\Delta E_{\mathrm{SLCP}}}{\Delta t}\,H+s\,E_{\mathrm{SLCP}}\Bigr],
$$

where $\mathrm{GWP}_H>0$ is the conventional global warming potential over the time horizon $H>0$ years, $E_{\mathrm{SLCP}}$ the emission rate that year, $\Delta E_{\mathrm{SLCP}}$ its change over the preceding $\Delta t>0$ years, and $r,s$ the weights of the rate and stock contributions, with $r+s=1$, $r>0$, $s\ge0$. Cain et al. fit $r=0.75$, $s=0.25$ with $H=100$; the earlier flow-only form has $r=1$, $s=0$. In the same accounting, warming is approximated by TCRE times cumulative warming-equivalent emissions, $\mathrm{TCRE}>0$ in kelvin per unit mass of $\mathrm{CO_2}$.

Apply this to a world emitting net $\mathrm{CO_2}$ at rate $e(t)$ and methane at a constant rate $E_{\mathrm{CH_4}}>0$ for all $t\ge t_0-\Delta t$, so that $\Delta E_{\mathrm{CH_4}}=0$ for $t\ge t_0$, and let warming after $t_0$ be $\Delta T(t)=\Delta T(t_0)+\mathrm{TCRE}\int_{t_0}^tW(\theta)\,d\theta$ with total warming-equivalent emissions $W=e+E_{\mathrm{CO_2we}}$.

**Theorem.** For $t\ge t_0$, $E_{\mathrm{CO_2we}}=s\,\mathrm{GWP}_HE_{\mathrm{CH_4}}$, and:

1. (net-zero $\mathrm{CO_2}$) if $e=0$, then $\Delta T(t)=\Delta T(t_0)+s\,\mathrm{TCRE}\,\mathrm{GWP}_HE_{\mathrm{CH_4}}(t-t_0)$: warming is constant when $s=0$ and rises slowly when $s>0$, at $s$ times the conventional same-horizon $\mathrm{GWP}_H$-based rate, which in the fitted case $H=100$, $s=0.25$ is a quarter of the $\mathrm{GWP}_{100}$-based rate;
2. (net-zero $\mathrm{GWP}_H$-weighted emissions) if $e+\mathrm{GWP}_HE_{\mathrm{CH_4}}=0$, then $W=-r\,\mathrm{GWP}_HE_{\mathrm{CH_4}}<0$ and $\Delta T(t)=\Delta T(t_0)-r\,\mathrm{TCRE}\,\mathrm{GWP}_HE_{\mathrm{CH_4}}(t-t_0)$, so temperature falls, at rate $0.75\,\mathrm{TCRE}\,\mathrm{GWP}_{100}E_{\mathrm{CH_4}}$ for the fitted weights.

Item 2 is the accounting behind the conclusion of Lynch et al. (Section 3.3.1) that offsetting stable methane emissions with $\mathrm{GWP}_{100}$-derived $\mathrm{CO_2}$ removals "would overstate the impacts of this methane and result in cooling, rather than temperature stabilisation". Both rates hold only as far as the TCRE approximation of warming by cumulative warming-equivalent emissions holds.

## Depends on

- [Transient climate response to cumulative emissions (TCRE)](../../carbon-cycle-feedbacks-and-impulse-response/transient-climate-response-to-cumulative-emissions.md)

## Proof depends on

- [Transient climate response to cumulative emissions (TCRE)](../../carbon-cycle-feedbacks-and-impulse-response/transient-climate-response-to-cumulative-emissions.md)

## Expansion

For $t\ge t_0$ the change term vanishes because methane emissions have been constant for at least $\Delta t$ years, leaving $E_{\mathrm{CO_2we}}=s\,\mathrm{GWP}_HE_{\mathrm{CH_4}}$. With $e=0$, $W=s\,\mathrm{GWP}_HE_{\mathrm{CH_4}}$ is constant and integrates to item 1. With $e=-\mathrm{GWP}_HE_{\mathrm{CH_4}}$, $W=(s-1)\,\mathrm{GWP}_HE_{\mathrm{CH_4}}=-r\,\mathrm{GWP}_HE_{\mathrm{CH_4}}$ by $r+s=1$, and it integrates to item 2.

## Sources

- M. Cain, J. Lynch, M. R. Allen, J. S. Fuglestvedt, D. J. Frame, and A. H. Macey, Improved calculation of warming-equivalent emissions for short-lived climate pollutants, npj Clim. Atmos. Sci. 2 (2019), 29, Eq. (1), [DOI:10.1038/s41612-019-0086-4](https://doi.org/10.1038/s41612-019-0086-4)
- J. Lynch, M. Cain, R. Pierrehumbert, and M. Allen, Demonstrating GWP*: a means of reporting warming-equivalent emissions that captures the contrasting impacts of short- and long-lived climate pollutants, Environ. Res. Lett. 15 (2020), 044023, Eq. (2) and Section 3.3.1, [DOI:10.1088/1748-9326/ab6d7e](https://doi.org/10.1088/1748-9326/ab6d7e)
- M. R. Allen, G. P. Peters, K. P. Shine, et al., Indicate separate contributions of long-lived and short-lived greenhouse gases in emission targets, npj Climate and Atmospheric Science 5 (2022), 5, [DOI:10.1038/s41612-021-00226-2](https://doi.org/10.1038/s41612-021-00226-2)
- J. S. Fuglestvedt, J. Rogelj, R. J. Millar, et al., Implications of possible interpretations of 'greenhouse gas balance' in the Paris Agreement, Phil. Trans. Roy. Soc. A 376 (2018), 20160445, [DOI:10.1098/rsta.2016.0445](https://doi.org/10.1098/rsta.2016.0445)
