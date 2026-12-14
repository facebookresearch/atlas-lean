# Polar stratospheric cloud heterogeneous activation and ClO dimer ozone-loss cycle

On polar stratospheric clouds, $\mathrm{HCl} + \mathrm{ClONO_2} \to \mathrm{Cl_2} + \mathrm{HNO_3}$ moves reservoir chlorine into photolabile $\mathrm{Cl_2}$; with steady intermediates, the sunlit ClO dimer cycle destroys ozone at rate $2k_d[M][\mathrm{ClO}]^2J/(J + k_{\mathrm{th}}[M])$, quadratic in $[\mathrm{ClO}]$ and free of atomic oxygen.

**Heterogeneous activation.** Inside a polar vortex at temperatures low enough for polar stratospheric clouds (PSCs), let the clouds provide surface area density $A > 0$, and let gas-phase $\mathrm{ClONO_2}$ react on them with adsorbed $\mathrm{HCl}$ with reaction probability $\gamma \in (0, 1]$. With mean molecular speed $\bar{v} > 0$ of $\mathrm{ClONO_2}$, gas-kinetic collision theory gives the first-order loss frequency $k_h = \gamma\bar{v}A/4$. Assume $[\mathrm{ClONO_2}]_0 > 0$, $\gamma$, $\bar{v}$ and $A$ constant in time, $\mathrm{HCl}$ in excess on the surface throughout, and gas-phase re-formation of $\mathrm{ClONO_2}$ is negligible (nitrogen oxides are held as $\mathrm{HNO_3}$ in the cloud particles).

**Theorem.**

(1) *Activation.* Under these assumptions $[\mathrm{ClONO_2}]_t = [\mathrm{ClONO_2}]_0e^{-k_ht}$, and the cumulative production of $\mathrm{Cl_2}$ up to time $t$, counted in chlorine atoms, is $2\left([\mathrm{ClONO_2}]_0 - [\mathrm{ClONO_2}]_t\right)$, which approaches $2[\mathrm{ClONO_2}]_0$; half of these chlorine atoms come from $\mathrm{HCl}$ and half from $\mathrm{ClONO_2}$. If instead $k_h \ge 0$ varies in time and is locally integrable, $[\mathrm{ClONO_2}]_t = [\mathrm{ClONO_2}]_0\exp(-\int_0^t k_h(s)\,ds)$, and activation is complete in the limit if and only if $\int_0^\infty k_h(s)\,ds = \infty$.

(2) *Dimer cycle.* Consider, in sunlight,

$$
\begin{aligned}
&\mathrm{ClO} + \mathrm{ClO} + M \xrightarrow{k_d} \mathrm{Cl_2O_2} + M, \qquad \mathrm{Cl_2O_2} + h\nu \xrightarrow{J} \mathrm{Cl} + \mathrm{ClOO}, \qquad \mathrm{Cl_2O_2} + M \xrightarrow{k_{\mathrm{th}}} 2\,\mathrm{ClO} + M, \\
&\mathrm{ClOO} + M \to \mathrm{Cl} + \mathrm{O_2} + M, \qquad 2\,(\mathrm{Cl} + \mathrm{O_3} \to \mathrm{ClO} + \mathrm{O_2}), \qquad \text{net: } 2\,\mathrm{O_3} \to 3\,\mathrm{O_2},
\end{aligned}
$$

with $k_d, J > 0$, $k_{\mathrm{th}} \ge 0$, $[M] > 0$, dimer formation counted as the event rate $R_{\mathrm{dim}} = k_d[M][\mathrm{ClO}]^2$, and the fast-intermediate reduction: steady states of the dimer, of $\mathrm{ClOO}$ and of $\mathrm{Cl}$, $d[\mathrm{Cl_2O_2}]/dt = R_{\mathrm{dim}} - (J + k_{\mathrm{th}}[M])[\mathrm{Cl_2O_2}] = 0$ and $d[\mathrm{ClOO}]/dt = d[\mathrm{Cl}]/dt = 0$, with this cycle as the only source and sink of $\mathrm{ClOO}$ and of $\mathrm{Cl}$. The contribution of this cycle to ozone loss is

$$
L_{\mathrm{dim}} = 2R_{\mathrm{dim}}\,\frac{J}{J + k_{\mathrm{th}}[M]} = 2k_d[M][\mathrm{ClO}]^2\,\frac{J}{J + k_{\mathrm{th}}[M]},
$$

which tends to $2k_d[M][\mathrm{ClO}]^2$ as $k_{\mathrm{th}}[M]/J \to 0$ (the cold polar vortex) and is approximately $2J(k_d/k_{\mathrm{th}})[\mathrm{ClO}]^2$ when thermal decomposition dominates. The rate does not involve $[\mathrm{O}]$, and doubling $[\mathrm{ClO}]$ multiplies it by $4$.

*Proof.* (1) The loss equation $d[\mathrm{ClONO_2}]/dt = -k_h[\mathrm{ClONO_2}]$ is linear, with constant frequency in the first case; each reacting $\mathrm{ClONO_2}$ consumes one $\mathrm{HCl}$ and yields one $\mathrm{Cl_2}$, two chlorine atoms. (2) Steady state of the dimer gives $[\mathrm{Cl_2O_2}] = R_{\mathrm{dim}}/(J + k_{\mathrm{th}}[M])$; write $q = J[\mathrm{Cl_2O_2}]$ for the photolysis rate and $r$ for the decomposition rate of $\mathrm{ClOO}$. Then $d[\mathrm{ClOO}]/dt = q - r = 0$ and $d[\mathrm{Cl}]/dt = q + r - L_{\mathrm{dim}} = 0$, where $L_{\mathrm{dim}}$ is the rate of $\mathrm{Cl} + \mathrm{O_3}$; hence $L_{\mathrm{dim}} = 2q$. Without the intermediate steady states the instantaneous ozone loss is $2q - d[\mathrm{ClOO}]/dt - d[\mathrm{Cl}]/dt$, which differs during transients.

The amount in (1) is cumulative production; after sunrise $\mathrm{Cl_2}$ photolyzes within minutes to $2\,\mathrm{Cl}$, which react with ozone to form $\mathrm{ClO}$, so the instantaneous $\mathrm{Cl_2}$ stock is smaller. Compared with the $\mathrm{ClO} + \mathrm{O}$ cycle, whose rate $2k_2[\mathrm{ClO}][\mathrm{O}]$ is limited by the scarce atomic oxygen of the sunlit lower stratosphere in spring, the dimer cycle runs fast once PSC chemistry has raised $[\mathrm{ClO}]$ to about a part per billion, because its rate scales with $[\mathrm{ClO}]^2$; together with the analogous $\mathrm{ClO} + \mathrm{BrO}$ cycle, it accounts for most of the Antarctic ozone hole.

## Depends on

- [Stratospheric chlorine reservoir partitioning and the ClO–NO null cycle](chlorine-reservoir-partitioning-and-null-cycles.md)

## Proof depends on

- [Stratospheric chlorine reservoir partitioning and the ClO–NO null cycle](chlorine-reservoir-partitioning-and-null-cycles.md)

## Sources

- L. T. Molina and M. J. Molina, Production of chlorine oxide (Cl2O2) from the self-reaction of the chlorine oxide (ClO) radical, J. Phys. Chem. 91 (1987), 433–436, [DOI:10.1021/j100286a035](https://doi.org/10.1021/j100286a035)
- S. Solomon, Stratospheric ozone depletion: A review of concepts and history, Rev. Geophys. 37 (1999), 275–316, [DOI:10.1029/1999RG900008](https://doi.org/10.1029/1999RG900008)
