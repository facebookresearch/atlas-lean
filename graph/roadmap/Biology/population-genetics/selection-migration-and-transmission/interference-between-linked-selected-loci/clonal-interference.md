# Clonal interference

This node covers competition between beneficial mutations that arise in different lineages of an asexual
population. In sexual populations such mutations can be recombined into one lineage; in asexual
populations the clones carrying them compete, which interferes with the progression of each mutation to
fixation. Gerrish and Lenski (1998) derive, for a model of this clonal interference, a fixation
probability for beneficial mutations, an expected substitution rate and an expected rate of fitness
increase; Desai and Fisher (2007) analyse the joint effect of multiple mutations and interference between
clones when beneficial mutations are common. Felsenstein (1974) argues that recombination has an
evolutionary advantage because it breaks down the random linkage disequilibrium that causes such
interference in finite populations.

## Depends on

- [Haploid selection](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)
  for parent choice proportional to positive fitnesses.
- [Multinomial distribution](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md)
  for the offspring counts by parent.
- [Two-locus linkage disequilibrium](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq.md).
- [Random mating with recombination](../../linkage-disequilibrium-and-haldane-s-map-functio/recombine.md).
- [Finite haploid Wright–Fisher chain](two-locus-finite-wright-fisher-with-selection-an.md)
  for the two-locus comparison without mutation.

## Proof depends on

- [Multinomial law of the offspring counts](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/has-law-fin-histogram.md)
  for independent choices of parent with the same law.
- [Fixation exclusivity for alleles in repulsion](hill-robertson-deficit-definition-and-r-0-lemmas.md)
  when the haplotype carrying both alleles is initially absent and there is neither recombination nor
  mutation.
- [Recombination recursion](../../linkage-disequilibrium-and-haldane-s-map-functio/recombine-eq-sub.md)
  for the frequency of the haplotype carrying both alleles before sampling.
- [Change in linkage disequilibrium](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq-recombine.md)
  in the recombination step alone.

## Related topics

- [Successional and concurrent regimes of beneficial mutations](successional-and-concurrent-mutation-regimes.md).
- [Speed of adaptation in the common-effect model](speed-of-adaptation-under-mutation-selection-balance.md).

## Expansion

The remaining targets are:

- an asexual Wright–Fisher model with beneficial mutations of given rate and distribution of fitness
  increments;
- the exact statement that, without recombination, two beneficial mutations that arise in different
  lineages cannot both be fixed unless a further mutation produces a genotype carrying both;
- the quantities Gerrish and Lenski (1998) derive for their model of clonal interference: the fixation
  probability of a beneficial mutation, the expected substitution rate, the expected selection coefficient
  of realized substitutions, the expected rate of fitness increase, and the probabilities that a
  beneficial mutation transiently reaches a frequency of at least $1\%$ or a majority, each with the
  population size, mutation rate and effect distribution of that model;
- the regime of Desai and Fisher (2007), in which beneficial mutations are common: a steady-state
  fitness variation set by the balance between selection and beneficial mutation, which grows
  logarithmically with population size and mutation rate, as does the rate of adaptation, stated with
  the scaling assumptions of that paper.

The asymptotic statements need the precisely stated large-population regime of their source and stay
separate from the exact finite statement.

## Sources

- P. J. Gerrish and R. E. Lenski, "The fate of competing beneficial mutations in an asexual
  population", Genetica 102–103 (1998), 127–144, <https://doi.org/10.1023/A:1017067816551>.
- M. M. Desai and D. S. Fisher, "Beneficial mutation–selection balance and the effect of linkage on
  positive selection", Genetics 176 (2007), 1759–1798, <https://doi.org/10.1534/genetics.106.067678>.
- J. Felsenstein, "The evolutionary advantage of recombination", Genetics 78 (1974), 737–756,
  <https://doi.org/10.1093/genetics/78.2.737>.
- R. A. Neher, "Genetic draft, selective interference, and population genetics of rapid adaptation",
  Annual Review of Ecology, Evolution, and Systematics 44 (2013), 195–215,
  <https://doi.org/10.1146/annurev-ecolsys-110512-135920> (review of genetic draft and selective
  interference in rapidly adapting populations).
