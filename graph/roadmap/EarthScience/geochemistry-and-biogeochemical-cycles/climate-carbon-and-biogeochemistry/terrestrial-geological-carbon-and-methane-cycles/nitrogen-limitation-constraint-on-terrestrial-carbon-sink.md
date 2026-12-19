# Stoichiometric nitrogen-limitation bound on terrestrial carbon uptake

If new vegetation and soil carbon must be built with marginal carbon-to-nitrogen ratios at most $r_v$ and $r_s$, extra ecosystem carbon storage cannot exceed $r_v\Delta N_v+r_s\Delta N_s$, and hence $\max(r_v,r_s)$ times the nitrogen made available by external inputs and by drawing down the mineral pool.

Consider an ecosystem over a period, with changes $\Delta C_v$, $\Delta C_s$ of vegetation and soil carbon, changes $\Delta N_v$, $\Delta N_s$ of their nitrogen, and a mineral (inorganic) nitrogen pool $N_m\ge0$ with initial value $N_m(0)$ and change $\Delta N_m$. Masses are in consistent units, for example grams per square meter, and C:N ratios are mass ratios. Assume:

1. (marginal stoichiometry) $\Delta C_v\le r_v\Delta N_v$ and $\Delta C_s\le r_s\Delta N_s$ for constants $r_v,r_s>0$; this holds, for example, when each pool starts at its maximum C:N ratio and never exceeds it, whereas upper bounds on the final ratios alone do not imply it;
2. (organic nitrogen gain) $\Delta N_v\ge0$ and $\Delta N_s\ge0$;
3. (nitrogen budget) $\Delta N_v+\Delta N_s+\Delta N_m=I-L$, where $I\ge0$ is the external input (fixation and deposition) and $L\ge0$ the losses (leaching and gaseous loss), and $\Delta N_m\ge-N_m(0)$ because the mineral pool cannot become negative.

Define the available nitrogen $\Delta N_{\mathrm{avail}}=I-L+N_m(0)$.

**Theorem.** Under these hypotheses

$$
\Delta C_v+\Delta C_s\le r_v\Delta N_v+r_s\Delta N_s\le\max(r_v,r_s)\,(\Delta N_v+\Delta N_s)\le\max(r_v,r_s)\,\Delta N_{\mathrm{avail}} .
$$

The first inequality is an equality if and only if $\Delta C_v=r_v\Delta N_v$ and $\Delta C_s=r_s\Delta N_s$ (this includes the case where a pool's carbon and nitrogen changes both vanish); the second if and only if every pool with ratio below $\max(r_v,r_s)$ gains no nitrogen; the third if and only if the mineral pool is exhausted, $\Delta N_m=-N_m(0)$. In particular, a $\mathrm{CO_2}$-fertilized carbon gain larger than $\max(r_v,r_s)\,\Delta N_{\mathrm{avail}}$ is impossible.

## Depends on

- [The closed nutrient–biomass total has zero derivative](../../closed-nutrient-biomass-model/nutrient-biomass-conservation.md)
- [Terrestrial vegetation–soil carbon pools and Q10 respiration warming loss](terrestrial-gpp-npp-and-soil-carbon-residence-time.md)

## Proof depends on

None.

## Expansion

Adding the two inequalities of hypothesis 1 gives the first step, an equality exactly when both are. The second step is $(\max(r_v,r_s)-r_v)\Delta N_v+(\max(r_v,r_s)-r_s)\Delta N_s\ge0$, a sum of nonnegative terms by hypothesis 2, vanishing exactly when each term vanishes. The third step uses hypothesis 3: $\Delta N_v+\Delta N_s=I-L-\Delta N_m\le I-L+N_m(0)$, and multiplies by $\max(r_v,r_s)>0$.

## Sources

- B. A. Hungate, J. S. Dukes, M. R. Shaw, Y. Luo, and C. B. Field, Nitrogen and Climate Change, Science 302 (2003), 1512–1513, [DOI:10.1126/science.1091390](https://doi.org/10.1126/science.1091390)
- S. Zaehle, Terrestrial nitrogen–carbon cycle interactions at the global scale, Phil. Trans. Roy. Soc. B 368 (2013), 20130125, [DOI:10.1098/rstb.2013.0125](https://doi.org/10.1098/rstb.2013.0125)
