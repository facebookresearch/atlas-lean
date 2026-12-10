# SEIRS reinfection ratio and prevalence when ν = 0

This page concerns the endemic equilibrium of the SEIRS model whose compartments are split by the number of infections, in the case without disease-induced mortality. It asks for closed forms, in terms of the model's rates, of the ratio of the reinfection profile and of the endemic infectious fraction.

Consider the SEIRS model with birth rate $b > 0$, natural death rate $\mu \ge 0$, contact rate $\beta > 0$, latency exit rate $\sigma > 0$, recovery rate $\gamma > 0$, waning rate $\omega > 0$ and disease-induced death rate $\nu \ge 0$, with susceptible, exposed, infectious and recovered totals $S$, $E$, $I$, $R$ and population $N = S + E + I + R$. Its fractions $\bar S = S/N$, $\bar E = E/N$, $\bar I = I/N$, $\bar R = R/N$ solve the aggregated normalized system

$$ \dot{\bar S} = b - (\beta-\nu)\bar S \bar I + \omega \bar R - b \bar S, \quad \dot{\bar E} = \beta \bar S \bar I - (\sigma+b)\bar E + \nu \bar I \bar E, \quad \dot{\bar I} = \sigma \bar E - (\gamma+b+\nu)\bar I + \nu \bar I^2, \quad \dot{\bar R} = \gamma \bar I - (\omega+b)\bar R + \nu \bar I \bar R. $$

Let

$$ \mathcal R_0 = \frac{\sigma}{\sigma+b} \cdot \frac{\beta}{\gamma+\nu+b}. $$

If $\mathcal R_0 > 1$, let $(\bar S^*, \bar E^*, \bar I^*, \bar R^*)$ be the unique positive equilibrium of the aggregated normalized system, and let

$$ \phi = \frac{\omega}{(\beta-\nu)\bar I^* + b} \cdot \frac{\gamma}{\omega + b - \nu \bar I^*} \cdot \frac{\bar I^*}{\bar S^*}, $$

the ratio of the geometric profile of the fractions split by infection count ([SEIRS reinfections: threshold and geometric law](seirs-reinfections-threshold-and-geometric-law.md)).

**Proposition.** Let $\mathcal R_0 > 1$. Without disease mortality ($\nu = 0$) everything is explicit: $\phi = \frac{\gamma\omega(\mathcal R_0 - 1)}{\beta(\omega+b) - \gamma\omega}$ and $\bar I^* = \frac{\mathcal R_0 - 1}{\mathcal R_0} \cdot \frac{\sigma b (\omega + b)}{(\gamma+b)(\sigma+b)(\omega+b) - \omega\gamma\sigma}$.

## Sources

- M. Fang and P.-A. Bliman, *Modelling, Analysis, Observability and Identifiability of Epidemic Dynamics with Reinfections*, arXiv:2201.10157 (2022), Corollary 1 (Section IV). <https://doi.org/10.48550/arXiv.2201.10157> Published version: 2022 European Control Conference (ECC) (2022) 278–283, <https://doi.org/10.23919/ecc55457.2022.9838334>.
