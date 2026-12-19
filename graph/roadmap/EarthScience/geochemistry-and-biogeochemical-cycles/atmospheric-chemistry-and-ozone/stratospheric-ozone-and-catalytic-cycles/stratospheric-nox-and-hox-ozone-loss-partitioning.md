# Stratospheric NOx and HOx radical partitioning ratios

Fast photochemical cycling fixes the stratospheric radical ratios $[\mathrm{NO_2}]/[\mathrm{NO}] = k_1[\mathrm{O_3}]/(J_{\mathrm{NO_2}} + k_2[\mathrm{O}])$ and $[\mathrm{HO_2}]/[\mathrm{OH}] = k_3[\mathrm{O_3}]/(k_4[\mathrm{O}] + k_5[\mathrm{O_3}])$, and with them the odd-oxygen loss rates of the $\mathrm{NO_x}$ and $\mathrm{HO_x}$ catalytic cycles.

**Setting.** Consider the reactions

$$
\begin{aligned}
&\mathrm{NO} + \mathrm{O_3} \xrightarrow{k_1} \mathrm{NO_2} + \mathrm{O_2}, \qquad \mathrm{NO_2} + h\nu \xrightarrow{J_{\mathrm{NO_2}}} \mathrm{NO} + \mathrm{O}, \qquad \mathrm{NO_2} + \mathrm{O} \xrightarrow{k_2} \mathrm{NO} + \mathrm{O_2}, \\
&\mathrm{OH} + \mathrm{O_3} \xrightarrow{k_3} \mathrm{HO_2} + \mathrm{O_2}, \qquad \mathrm{HO_2} + \mathrm{O} \xrightarrow{k_4} \mathrm{OH} + \mathrm{O_2}, \qquad \mathrm{HO_2} + \mathrm{O_3} \xrightarrow{k_5} \mathrm{OH} + 2\,\mathrm{O_2},
\end{aligned}
$$

with all coefficients positive, given $[\mathrm{O_3}] > 0$ and $[\mathrm{O}] \ge 0$, and family totals $[\mathrm{NO_x}] = [\mathrm{NO}] + [\mathrm{NO_2}] > 0$ and $[\mathrm{HO_x}] = [\mathrm{OH}] + [\mathrm{HO_2}] > 0$. Assume steady state within each family, and neglect cross-family reactions such as $\mathrm{HO_2} + \mathrm{NO}$, reservoir formation, and other $\mathrm{HO_x}$ reactions such as $\mathrm{OH} + \mathrm{O}$.

**Theorem.** Within each family the partition is unique:

$$
\frac{[\mathrm{NO_2}]}{[\mathrm{NO}]} = \frac{k_1[\mathrm{O_3}]}{J_{\mathrm{NO_2}} + k_2[\mathrm{O}]}, \qquad \frac{[\mathrm{HO_2}]}{[\mathrm{OH}]} = \frac{k_3[\mathrm{O_3}]}{k_4[\mathrm{O}] + k_5[\mathrm{O_3}]},
$$

and the families destroy odd oxygen at the rates

$$
L_{\mathrm{NO_x}} = 2k_2[\mathrm{NO_2}][\mathrm{O}], \qquad L_{\mathrm{HO_x}} = 2(k_4[\mathrm{O}] + k_5[\mathrm{O_3}])[\mathrm{HO_2}] = 2k_3[\mathrm{OH}][\mathrm{O_3}].
$$

*Proof.* The $\mathrm{NO_2}$ budget $k_1[\mathrm{NO}][\mathrm{O_3}] = (J_{\mathrm{NO_2}} + k_2[\mathrm{O}])[\mathrm{NO_2}]$ and the $\mathrm{HO_2}$ budget $k_3[\mathrm{OH}][\mathrm{O_3}] = (k_4[\mathrm{O}] + k_5[\mathrm{O_3}])[\mathrm{HO_2}]$ give the ratios, and together with the fixed totals each determines both members. $\mathrm{NO_2}$ photolysis followed by $\mathrm{O} + \mathrm{O_2} + M$ returns the odd oxygen used by $\mathrm{NO} + \mathrm{O_3}$, so the only net loss in the $\mathrm{NO_x}$ family is the cycle closed by $\mathrm{NO_2} + \mathrm{O}$, which removes $\mathrm{O_3}$ and $\mathrm{O}$. In the $\mathrm{HO_x}$ family every cycle starts with $\mathrm{OH} + \mathrm{O_3}$ and closes either with $\mathrm{HO_2} + \mathrm{O}$ (net $\mathrm{O} + \mathrm{O_3} \to 2\mathrm{O_2}$) or with $\mathrm{HO_2} + \mathrm{O_3}$ (net $2\mathrm{O_3} \to 3\mathrm{O_2}$); each closure removes two odd oxygens, and at steady state the closure rate equals the initiation rate.

Because $[\mathrm{O}]/[\mathrm{O_3}]$ increases steeply with altitude, the $\mathrm{NO_x}$ loss, which needs atomic oxygen, is weak in the lower stratosphere, whereas the $\mathrm{HO_x}$ cycle closed by $\mathrm{HO_2} + \mathrm{O_3}$ needs none. The odd-oxygen budgets of full photochemical models for midlatitude conditions (Brasseur and Solomon, Section 5.8; Jacob, Section 10.2) find that $\mathrm{NO_x}$ is the largest sink in the middle stratosphere and $\mathrm{HO_x}$ in the lower and upper stratosphere; the altitudes of the crossovers depend on latitude, season and composition and come from those models, not from the partition formulas alone.

## Depends on

- [Catalytic odd-oxygen destruction cycles and chain length](catalytic-ozone-destruction-cycles-and-chain-length.md)

## Proof depends on

- [Catalytic odd-oxygen destruction cycles and chain length](catalytic-ozone-destruction-cycles-and-chain-length.md)

## Sources

- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Sections 10.2.1–10.2.2; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
- G. Brasseur and S. Solomon, Aeronomy of the Middle Atmosphere, 3rd ed., Springer (2005), Sections 5.4, 5.5 and 5.8, [DOI:10.1007/1-4020-3824-0](https://doi.org/10.1007/1-4020-3824-0)
