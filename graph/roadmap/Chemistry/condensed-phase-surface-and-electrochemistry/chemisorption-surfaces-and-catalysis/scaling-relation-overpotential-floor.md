# Linear-Scaling-Relation Lower Bound on the Oxygen-Evolution Overpotential

If the OOH and OH adsorption free energies differ by a catalyst-independent constant $c$, every catalyst for four-step oxygen evolution has theoretical overpotential at least $c/(2e)-1.23$ V, about 0.37 V for $c\approx3.2$ eV.

Consider oxygen evolution $2\mathrm{H_2O}\to\mathrm{O_2}+4(\mathrm{H^+}+e^-)$ through adsorbed $\mathrm{OH}^*$, $\mathrm{O}^*$, $\mathrm{OOH}^*$, with each step releasing one proton–electron pair, analyzed at electrode potential $U=0$ on the reversible hydrogen scale. Let $\Delta G_{\mathrm{OH}}$, $\Delta G_{\mathrm{O}}$, $\Delta G_{\mathrm{OOH}}$ (in eV) be the adsorption free energies relative to $\mathrm{H_2O}$ and $\mathrm{H_2}$, and define the step free energies

$$
\Delta G_1=\Delta G_{\mathrm{OH}},\quad \Delta G_2=\Delta G_{\mathrm{O}}-\Delta G_{\mathrm{OH}},\quad \Delta G_3=\Delta G_{\mathrm{OOH}}-\Delta G_{\mathrm{O}},\quad \Delta G_4=4.92\ \mathrm{eV}-\Delta G_{\mathrm{OOH}},
$$

so that $\sum_{i=1}^4\Delta G_i=4.92$ eV $=4\times1.23$ eV. The limiting potential is $U_L=\max_i\Delta G_i/e$ and the theoretical overpotential is $\eta=U_L-1.23$ V.

**Theorem.** If $\Delta G_{\mathrm{OOH}}-\Delta G_{\mathrm{OH}}=c$ for a real constant $c$, then $\Delta G_2+\Delta G_3=c$, hence $\max(\Delta G_2,\Delta G_3)\ge c/2$ and

$$
\eta\ \ge\ \max\Big(\frac{c}{2e}-1.23\ \mathrm{V},\ 0\Big).
$$

The bound $\eta=c/(2e)-1.23$ V is attained if and only if $\Delta G_2=\Delta G_3=c/2$ and $\Delta G_1,\Delta G_4\le c/2$; such step energies exist if and only if $c\ge2.46$ eV. For $c=3.2$ eV the bound is $\eta\ge0.37$ V.

## Context

The near-constant offset between OOH and OH binding, found across metals and oxides, means one cannot tune the two middle steps independently. The resulting overpotential floor explains the universal top of the OER volcano and motivates strategies that break the scaling relation.

## Depends on

None.

## Proof depends on

None.

## Expansion

Telescoping gives $\Delta G_2+\Delta G_3=\Delta G_{\mathrm{OOH}}-\Delta G_{\mathrm{OH}}=c$, and the maximum of two reals is at least their mean, so $U_L\ge c/(2e)$. Also $U_L\ge\frac14\sum_i\Delta G_i/e=1.23$ V, giving $\eta\ge0$. Equality in the first bound forces $\Delta G_2=\Delta G_3=c/2$ and all other steps at most $c/2$; since $\Delta G_1+\Delta G_4=4.92\ \mathrm{eV}-c$, both can be at most $c/2$ exactly when $4.92\ \mathrm{eV}-c\le c$. The prerequisites are only finite sums and the max–mean inequality, together with the computational-hydrogen-electrode convention fixing the 4.92 eV total.

## Sources

- [J. Rossmeisl, A. Logadottir, J. K. Nørskov, Electrolysis of water on (oxidized) metal surfaces, Chem. Phys. 319 (2005) 178–184](https://doi.org/10.1016/j.chemphys.2005.05.038)
- [I. C. Man et al., Universality in oxygen evolution electrocatalysis on oxide surfaces, ChemCatChem 3 (2011) 1159–1165](https://doi.org/10.1002/cctc.201000397)
