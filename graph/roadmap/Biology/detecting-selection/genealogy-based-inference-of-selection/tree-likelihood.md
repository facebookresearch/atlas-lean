# Probability of the lineage counts given the trajectory

For lineage data $D$, $K$ epochs
and a frequency trajectory $X$, with $i^*$ = `mutationEpoch K X`,

$$P(C \mid X, N) = \prod_{i < i^*} P(C^{\mathrm{der}}_{i+1} \mid C^{\mathrm{der}}_i,
  z^{\mathrm{der}}_i)\, P(C^{\mathrm{anc}}_{i+1} \mid C^{\mathrm{anc}}_i, z^{\mathrm{anc}}_i)
  \prod_{i = i^*}^{K-1} P(C^{\mathrm{mix}}_{i+1} \mid C^{\mathrm{mix}}_i, z^{\mathrm{mix}}_i).$$

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and methods, Eq. (2).
