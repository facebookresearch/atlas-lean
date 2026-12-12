# Basic reproduction number with asymptomatic and travel-restricted infection

Consider the within-city influenza scheme with compartments $S$ (susceptible), $L$ (latent), $I_t$ (symptomatic, allowed to travel), $I_{nt}$ (symptomatic, not travelling), $I_a$ (asymptomatic) and $R$ (recovered), in a population of size $N$ without vital dynamics:

- susceptibles are infected at rate $\beta\,(I_t + I_{nt} + r_\beta I_a)\,S/N$, with relative infectiousness $r_\beta \in [0, 1]$ of asymptomatic cases, and enter $L$;
- latent individuals become infectious at rate $\varepsilon$; a fraction $p_a$ become asymptomatic and the rest symptomatic, of whom a fraction $p_t$ travel and $1 - p_t$ do not;
- all infectious classes recover at rate $\mu$.

Then the basic reproduction number, the spectral radius of the next-generation matrix at the disease-free equilibrium $S = N$, is

$$\mathcal R_0 \;=\; \frac{\beta}{\mu}\,\bigl(1 - p_a + r_\beta\, p_a\bigr),$$

independent of $\varepsilon$ and $p_t$.

## Remarks

The source's claims beyond the statement above. "The large-scale therapeutic usage of AV drugs in all hit countries would be able to mitigate a pandemic effect with a reproductive rate as high as 1.9 during the first year; with AV supply use sufficient to treat approximately 2% to 6% of the population, in conjunction with efficient case detection and timely drug distribution." "In the case of limited AV supplies and pandemics with a reproductive rate as high as 1.9, we demonstrate that the more cooperative the strategy, the more effective are the containment results in all regions of the world, including those countries that made part of their resources available for global use." (Colizza et al., PLoS Medicine 4(1) (2007) e13, Abstract, Conclusions.)

## Sources

- V. Colizza, A. Barrat, M. Barthélemy, A.-J. Valleron, A. Vespignani, "Modeling the worldwide spread of pandemic influenza: baseline case and containment interventions", *PLoS Medicine* 4(1) (2007) e13, Methods, "The Model" and "Reproductive Number R0", <https://doi.org/10.1371/journal.pmed.0040013> (PMC1779816).
