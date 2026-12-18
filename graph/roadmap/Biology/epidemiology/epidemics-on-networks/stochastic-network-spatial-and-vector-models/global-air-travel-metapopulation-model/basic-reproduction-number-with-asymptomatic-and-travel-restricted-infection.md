# Basic reproduction number with asymptomatic and travel-restricted infection

Consider the within-city influenza scheme with compartments $S$ (susceptible), $L$ (latent), $I_t$ (symptomatic, allowed to travel), $I_{nt}$ (symptomatic, not travelling), $I_a$ (asymptomatic) and $R$ (recovered), in a population of size $N$ without vital dynamics:

- susceptibles are infected at rate $\beta\,(I_t + I_{nt} + r_\beta I_a)\,S/N$, with relative infectiousness $r_\beta \in [0, 1]$ of asymptomatic cases, and enter $L$;
- latent individuals become infectious at rate $\varepsilon$; a fraction $p_a$ become asymptomatic and the rest symptomatic, of whom a fraction $p_t$ travel and $1 - p_t$ do not;
- all infectious classes recover at rate $\mu$.

Then the basic reproduction number, the spectral radius of the next-generation matrix at the disease-free equilibrium $S = N$, is

$$\mathcal R_0 \;=\; \frac{\beta}{\mu}\,\bigl(1 - p_a + r_\beta\, p_a\bigr),$$

independent of $\varepsilon$ and $p_t$.

## Remarks

The source's claims beyond the statement above. Large-scale treatment with AV drugs in every affected country could mitigate a pandemic with a reproductive rate of up to 1.9 over its first year, provided the AV stockpile covers roughly 2–6% of the people and cases are detected efficiently and drugs distributed promptly; and, when AV stocks are scarce and the reproductive rate is up to 1.9, containment improves in every region of the world as the strategy becomes more cooperative, including in the countries that shared some of their stockpiles for global use (Colizza et al., PLoS Medicine 4(1) (2007) e13, Abstract, Conclusions.)

## Sources

- V. Colizza, A. Barrat, M. Barthélemy, A.-J. Valleron, A. Vespignani, "Modeling the worldwide spread of pandemic influenza: baseline case and containment interventions", *PLoS Medicine* 4(1) (2007) e13, Methods, "The Model" and "Reproductive Number R0", <https://doi.org/10.1371/journal.pmed.0040013> (PMC1779816).
