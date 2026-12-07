# Poisson-mixture limit under slow promoter kinetics

For finitely many genes and
nonempty promoter configurations, monomer production is nonnegative, degradation and both
multimerization rates are positive, and multimer sizes are positive integers. Slow reactions
change promoter configuration, bind or release one transcription-factor multimer, and have
nonnegative rates. Zero production is allowed, giving degenerate Poisson components.

Assume a unique stationary CME law for every sufficiently small positive `ε` and the
first-order expansion of Eq. (8). Here that expansion is explicitly interpreted in
rate-weighted ℓ¹: its coefficients and stationary laws have summable rate-weighted absolute
mass, and the remainder is `o(ε)` in that mass. This integrability condition justifies the
infinite marginal and generator-averaging sums; pointwise asymptotics alone would not do so.
The existence of the expansion is a hypothesis, not a stochastic-stability result proved by
the source. Frozen-network non-explosion is the prerequisite recorded in
`ComplexBalancedNonExplosionWanted.ae_tendsto_jumpTime_of_isComplexBalanced` for positive
complex-balanced equilibria; no replacement of that prerequisite is declared here.

The frozen law is the product of independent monomer and multimer Poisson laws. The joint
stationary law converges in ℓ¹, and its monomer marginal converges pointwise, to the mixture
whose probability weights are stationary for the averaged finite promoter chain. Each
binding reaction averages to `α` times its conditional multimer mean; unbinding averages
to its constant rate. All generators use row rates.

## Sources

- M. A. Al-Radhawi, D. Del Vecchio and E. D. Sontag, "Multi-modality in gene regulatory networks with slow promoter kinetics", PLoS Computational Biology 15 (2019), e1006784, Propositions 1–2, Theorem 3, Corollary 4 and Eqs. (2)–(12), https://doi.org/10.1371/journal.pcbi.1006784.
