# Inconsistency of fully partitioned maximum likelihood under the multispecies coalescent

**Inconsistency of fully partitioned maximum likelihood under the multispecies
coalescent.** For every locus length `L ≥ 1` there is a four-species ultrametric species
tree with positive branch lengths and positive branch-specific rates `(θ, μ)` such that,
for data generated under MSC+CFN, as the number of loci `m → ∞` the partitioned maximum
likelihood quartet is unique and differs from the species tree's quartet with probability
tending to `1`.

The source proves this four-taxon case: the true quartet is `ab|cd` while partitioned
likelihood converges to `ac|bd` on a Felsenstein-zone tree with long `a, c` branches. The
source chooses a species tree that is highly likely to produce gene trees matching it.
`L ≥ 1` is the source's hypothesis, stated in its Claims; `L = 0` carries no information.
Branch times are in one scale with per-branch coalescence (`2 / θ`) and mutation (`μ`) rates,
a reparametrization of the source's per-branch lengths and rates. Probabilities use the noise
outer measure.

## Sources

- S. Roch, M. Nute and T. Warnow, *Long-branch attraction in species tree estimation: inconsistency of partitioned likelihood and topology-based summary methods*, arXiv:1803.02800, Theorem 1, https://doi.org/10.48550/arXiv.1803.02800. Published version: Systematic Biology 68 (2019) 281–297, https://doi.org/10.1093/sysbio/syy061.
