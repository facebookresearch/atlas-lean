# Effective population size with overlapping generations

Let $N \ge 2$ be an integer. In the neutral Moran model of $N$ haploid individuals, each step replaces
one individual with the offspring of a parent. Choose the individual to replace and the parent
independently and uniformly from the same $N$ individuals present before the step, allowing the two
choices to coincide. Make fresh independent choices at each step.

Give the initial gene copies labels that agree exactly for copies identical by descent. Each offspring
inherits its parent's label. For each integer $t \ge 0$, let $h_t$ be the probability that two distinct
gene copies sampled uniformly after $t$ steps are not identical by descent, that is, have different
labels. Then

$$h_{t+1} = \left(1 - \frac{2}{N^2}\right) h_t.$$

Count $N$ steps, including self-replacements, as one generation. The inbreeding effective size $N_e$
is measured in gene copies and need not be an integer. It matches the haploid Wright–Fisher and
Moran multipliers of non-identity by descent over one generation:

$$1 - \frac{1}{N_e} = \left(1 - \frac{2}{N^2}\right)^N, \qquad
N_e = \frac{1}{1 - (1 - 2/N^2)^N} \sim \frac{N}{2} \quad (N \to \infty).$$

For a finite age schedule, use the Leslie matrix convention: the first row records fertility in each
age class and the subdiagonal records survival probabilities between successive classes. Survivorship
is the probability of reaching a given class from birth. Lifetime offspring number counts all the
offspring an individual produces across the classes it reaches.

In general, overlapping generations change the effective size through
the variance of lifetime offspring number, and Hill (1972) expresses the effective size in terms of that
variance.

## Depends on

- [Neutral Moran genealogy as a relabeled Cannings model](../moran-model/moran-model-genealogy-per-step-c-2-n-2-and-time.md)
- [Inbreeding, variance and eigenvalue effective population sizes](effective-population-size-definitions.md)
- [Leslie matrix](../../population-dynamics/structured-population-models-and-demography/leslie-matrix-model/leslie-matrix.md)
- [Survivorship](../../population-dynamics/structured-population-models-and-demography/leslie-matrix-model/survivorship.md)

## Proof depends on

- [Moran process as a stochastic matrix](../moran-model/moran-matrix.md)
- [One-step decay of heterozygosity under Wright–Fisher drift](../wright-fisher-markov-chain/sum-prob-mul-heterozygosity.md)

## Expansion

The following results need separate pages, each with the model and assumptions of its source:

- The one-step Moran recursion for non-identity by descent and the exact inbreeding effective size
  for $N$ steps per generation, with its large-$N$ asymptotic.
- Felsenstein (1971): the inbreeding and variance effective numbers for an age-structured population,
  with the age-specific survival and reproduction laws, generation length and hypotheses for each formula.
- Hill (1972): the effective size in terms of the variance of lifetime offspring number, with the
  age-structured model, the offspring counted, the generation length and the assumptions on survival
  and reproduction.

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text, University of Washington, version of December 2019), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section VI.8 "Other effects on effective population number", subsection "Overlapping
  generations", equations (VI-55)–(VI-57), pp. 273–274.
- J. Felsenstein, "Inbreeding and variance effective numbers in populations with overlapping
  generations", Genetics 68 (1971), 581–597, <https://doi.org/10.1093/genetics/68.4.581>.
- W. G. Hill, "Effective size of populations with overlapping generations", Theoretical Population
  Biology 3 (1972), 278–289, <https://doi.org/10.1016/0040-5809(72)90004-4>.
