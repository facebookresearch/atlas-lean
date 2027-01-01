# Reproduction number of regions that do not exchange infection

In the [pulse vaccination model for connected regions](pulse-vaccination-model-for-connected-regions.md) suppose that there are no infections between different regions and no movement of infectious people, and that the reservoirs do not infect: $\beta_{ij}=0$ for $i\ne j$, $k_{ij}=0$ and $\epsilon_{ij}=0$ for all $i,j$. Write $\beta_i=\beta_{ii}$. Susceptible people can still move. Then

$$
R_e=\max_{1\le i\le N}\ \frac1{(\mu_i+\gamma_i)\tau}\int_0^\tau\beta_i(t)\,\overline S_i(t)\,dt .
$$

The regions are linked only through $\overline S$, which depends on the pulses in all regions. The times of the pulses relative to the maxima of the rates $\beta_i$ matter for the integrals.

## Depends on

- [Pulse vaccination model for connected regions](pulse-vaccination-model-for-connected-regions.md)

## Proof depends on

- [Spectral radius formula in a complex Banach algebra](../../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md) (Mathlib, `spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius`), for the bounded operators on the continuous periodic functions

## Expansion

Compare the formula with the one in Section 6 of the cited article for two regions with pulses that are shifted by a phase.

## Sources

- Cameron Browne, Robert Smith?, Lydia Bourouiba, "From regional pulse vaccination to global disease eradication: insights from a mathematical model of Poliomyelitis", Journal of Mathematical Biology 71(1) (2015), 215–253, <https://doi.org/10.1007/s00285-014-0810-y>; arXiv version (2013), <https://doi.org/10.48550/arXiv.1309.0265>, to which the locators refer: Section 6, for two regions.

The statement in this form and its proof are derived here.
