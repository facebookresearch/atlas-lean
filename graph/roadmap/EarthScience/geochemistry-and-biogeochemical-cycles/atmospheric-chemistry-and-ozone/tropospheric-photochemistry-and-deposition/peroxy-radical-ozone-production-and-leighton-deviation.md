# Peroxy-radical tropospheric ozone production and Leighton ratio exceedance

Adding $\mathrm{HO_2} + \mathrm{NO}$ and $\mathrm{RO_2} + \mathrm{NO}$ to the $\mathrm{NO}$–$\mathrm{NO_2}$–$\mathrm{O_3}$ triad gives the steady Leighton ratio $\Phi = 1 + (k_2[\mathrm{HO_2}] + k_3[\mathrm{RO_2}])/(k_1[\mathrm{O_3}]) \ge 1$, above one exactly when peroxy radicals are present, and ozone production $(k_2[\mathrm{HO_2}] + k_3[\mathrm{RO_2}])[\mathrm{NO}]$.

**Setting.** To the Leighton triad ($\mathrm{NO_2}$ photolysis with frequency $J > 0$, ozone formation from the O atom, and $\mathrm{NO} + \mathrm{O_3} \to \mathrm{NO_2} + \mathrm{O_2}$ with coefficient $k_1 > 0$) add

$$
\mathrm{HO_2} + \mathrm{NO} \xrightarrow{k_2} \mathrm{OH} + \mathrm{NO_2}, \qquad \mathrm{RO_2} + \mathrm{NO} \xrightarrow{k_3} \mathrm{RO} + \mathrm{NO_2},
$$

with $k_2, k_3 > 0$. Here $\mathrm{HO_2}$ comes from pathways including CO oxidation ($\mathrm{OH} + \mathrm{CO} \to \mathrm{H} + \mathrm{CO_2}$, then $\mathrm{H} + \mathrm{O_2} + M \to \mathrm{HO_2} + M$), and $\mathrm{RO_2}$ denotes the organic peroxy radicals formed by OH oxidation of methane (giving $\mathrm{CH_3O_2}$) and other organic compounds, lumped with one effective coefficient for their $\mathrm{NO_2}$-producing branch. Treat $[\mathrm{HO_2}], [\mathrm{RO_2}] \ge 0$, $[\mathrm{NO}] > 0$ and $[\mathrm{O_3}] > 0$ as given, assume $\mathrm{NO_2}$ is in photochemical steady state, and neglect other sources and sinks of $\mathrm{NO_2}$, such as $\mathrm{OH} + \mathrm{NO_2} \to \mathrm{HNO_3}$.

**Theorem.** Under these assumptions the steady state of $\mathrm{NO_2}$ satisfies $J[\mathrm{NO_2}] = (k_1[\mathrm{O_3}] + k_2[\mathrm{HO_2}] + k_3[\mathrm{RO_2}])[\mathrm{NO}]$, so the Leighton ratio is

$$
\Phi = \frac{J[\mathrm{NO_2}]}{k_1[\mathrm{NO}][\mathrm{O_3}]} = 1 + \frac{k_2[\mathrm{HO_2}] + k_3[\mathrm{RO_2}]}{k_1[\mathrm{O_3}]} \ge 1,
$$

with $\Phi > 1$ exactly when $[\mathrm{HO_2}] + [\mathrm{RO_2}] > 0$ and $\Phi = 1$ otherwise. Within these truncated reactions, the net rate of change of ozone is

$$
P(\mathrm{O_3}) = J[\mathrm{NO_2}] - k_1[\mathrm{NO}][\mathrm{O_3}] = (k_2[\mathrm{HO_2}] + k_3[\mathrm{RO_2}])[\mathrm{NO}] = k_1[\mathrm{NO}][\mathrm{O_3}]\,(\Phi - 1) \ge 0.
$$

*Proof.* The $\mathrm{NO_2}$ budget is $d[\mathrm{NO_2}]/dt = -J[\mathrm{NO_2}] + (k_1[\mathrm{O_3}] + k_2[\mathrm{HO_2}] + k_3[\mathrm{RO_2}])[\mathrm{NO}]$, and setting it to zero gives the first identity; dividing by $k_1[\mathrm{NO}][\mathrm{O_3}] > 0$ gives $\Phi$. Each $\mathrm{NO_2}$ photolysis yields one ozone molecule and each $\mathrm{NO} + \mathrm{O_3}$ reaction destroys one, so within these reactions ozone changes at the rate $J[\mathrm{NO_2}] - k_1[\mathrm{NO}][\mathrm{O_3}]$, which the steady-state identity reduces to the peroxy terms.

$P(\mathrm{O_3})$ is the production of new odd oxygen before other sinks, not the gross photolytic formation flux $J[\mathrm{NO_2}]$. Net production in air subtracts ozone losses absent here, such as photolysis to $\mathrm{O}(^1\mathrm{D})$ followed by reaction with water, $\mathrm{HO_2} + \mathrm{O_3}$, $\mathrm{OH} + \mathrm{O_3}$ and deposition. Measured Leighton ratios above one are thus a signature of peroxy radicals converting $\mathrm{NO}$ to $\mathrm{NO_2}$ without consuming ozone, which is how the oxidation of CO and organic compounds in the presence of $\mathrm{NO_x}$ makes tropospheric ozone; measurement errors and unmodeled $\mathrm{NO_2}$ sinks also move $\Phi$, so the inference needs the hypotheses above.

## Depends on

- [Leighton photostationary state for the tropospheric NO–NO2–O3 triad](leighton-photostationary-state-for-tropospheric-ozone.md)

## Proof depends on

- [Leighton photostationary state for the tropospheric NO–NO2–O3 triad](leighton-photostationary-state-for-tropospheric-ozone.md)

## Sources

- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Sections 6.2–6.4
- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Sections 11.3.2–11.3.3; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
