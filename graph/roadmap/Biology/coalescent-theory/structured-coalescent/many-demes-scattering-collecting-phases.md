# Scattering and collecting phases of the many-demes coalescent

For a population subdivided into a large number of demes, Wakeley and Aliacar (2001, Abstract) state that the genealogy of any sample has two phases: a brief sample-size adjustment, followed by a coalescent process that dominates the history. They show that this holds for metapopulations with extinction and recolonization as well as migration, for any structure in which the number of possible source demes of migrants and colonists of each deme is large, and give the mean numbers of pairwise differences within and between demes. Wakeley (1999, Abstract), assuming symmetric migration among all pairs of a large number of demes, shows that a single abrupt change of deme size, number of demes or migration rate acts on the genealogy exactly as a change of the ancestral effective population size, and derives the expected numbers of sites segregating at given frequencies in a sample from several demes. Mazet, Rodríguez, Grusea, Boitard and Chikhi (2016) use Wakeley's term scattering phase for the initial adjustment and note that strong-migration approximations amount to assuming that this phase is very short: in their $n$-island computations with very large migration rates the inverse instantaneous coalescence rate of two genes from one deme stays near the value for the whole population except in the most recent past.

## Depends on

- [Structured coalescent for $n$ lineages and its island-model rates](structured-coalescent-for-n-lineages-with-a-gene.md)
- [Rate matrix of Kingman's partition-valued coalescent](../partition-valued-kingman-coalescent/partition-rate.md)
- [Piecewise-constant population-size history](../site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/piecewise-history.md)
- [Infinite-sites mutation on a finite genealogy](../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/branch-mutation-kernel.md)
- [Inverse instantaneous coalescence rate](../inverse-instantaneous-coalescence-rate/iicr.md)

## Proof depends on

- [Möhle's lemma on Markov chains with two time scales](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/mohle-s-separation-of-timescales-lemma-for-finit.md)
- [Distribution of the pairwise coalescence time in the island model](island-coalescence-time-distribution.md)
- [Two-branch Poisson marking and the conditional pair-count law](pairwise-mutation-counts/branch-law.md)
- [Mean pairwise differences from an integrable coalescence time](pairwise-mutation-counts/mean-differences.md)
- [Lineage counts and epoch lengths for piecewise-constant histories](../site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/piecewise-constant-demography.md)
- [Total branch length subtending a given number of sample copies](../site-frequency-spectrum/expected-site-frequency-spectrum/sfs-length.md)
- [Mean site-frequency counts in terms of mean branch lengths by frequency class](../site-frequency-spectrum/covariances-of-the-site-frequency-spectrum/integral-count.md)

## Expansion

1. For a sample from a few of the $D$ island demes, the law of the number of lineages in distinct demes at the end of scattering by migration and within-deme coalescence. For a pair from one deme, the short-time behavior of the inverse instantaneous coalescence rate under strong migration.
2. Convergence as $D \to \infty$ to a two-phase genealogy whose collecting phase is Kingman's coalescent on a time scale of order $D$ with a migration-dependent clock. The extension to extinction and recolonization and the mean pairwise differences within and between demes.
3. The change in ancestral effective size equivalent to a single abrupt change in deme size, number of demes or migration rate, and the resulting expected site frequency spectrum for a sample from several demes.

## Sources

- J. Wakeley and N. Aliacar, Gene genealogies in a metapopulation, Genetics 159 (2001), 893–905, Abstract. <https://doi.org/10.1093/genetics/159.2.893>
- J. Wakeley, Nonequilibrium migration in human history, Genetics 153 (1999), 1863–1871, Abstract. <https://doi.org/10.1093/genetics/153.4.1863>
- O. Mazet, W. Rodríguez, S. Grusea, S. Boitard and L. Chikhi, On the importance of being structured: instantaneous coalescence rates and human evolution—lessons for ancestral population size inference?, Heredity 116 (2016), 362–371, discussion of Figure 1. <https://doi.org/10.1038/hdy.2015.104>
