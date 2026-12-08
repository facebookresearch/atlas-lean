# Pooled-sequencing likelihood and its Gaussian approximation

The latent law is the founder-initialized multi-locus diploid Wright–Fisher chain:
random mating, relative fitnesses `1`, `1 + hs`, `1 + s` at `candidate`, meiosis with
independent adjacent-interval switches, and multinomial sampling of `2N` gametes.
Founders are nonnegative normalized frequencies of an integer configuration of `2N`
gametes. Positive fitnesses allow overdominance (`h > 1`). Recombination is indexed by
the `L - 1` adjacent intervals; the pairwise fraction is
`(1 - ∏(1 - 2r)) / 2` over the intervening intervals. This no-interference convention is
the formalization's choice: the source gives recombination fractions only within its two-
and three-locus models. Sampling generations are strictly increasing. There is at least one
sampling generation, locus and replicate, and every read count is at most its coverage.

In the neutral case, one-site marginals are the canonical `wrightFisher (2N)` laws,
and two-site, two-time marginals are projections of the canonical haplotype
`twoGenerationLaw`. These are conclusions, including coincident loci, both time
orders, and temporal covariances. Their integrals determine the exact mean and
covariance; no low-dimensional marginal identity is assumed. The drift-corrected
expansion of these moments has a remainder and is not asserted to be exact here.
For selection, the source uses approximate low-dimensional calculations. The
selected clause takes supplied one- and two-locus probability laws supported on the
frequency cube, a positive semidefinite moment matrix, and explicit moment-error
bounds; its Gaussian reproduces those supplied moments within the assumed errors
of the full Wright–Fisher moments. No selected marginal equality or error rate is
claimed. Both this selected approximation and the ideal Gaussian, which uses the
exact full-law moments for every parameter, define likelihoods with the density,
deep-coverage, and conditional inference properties below.

Sequencing is independently binomial conditional on the latent path. The exact
likelihood is a measure integral, allowing discrete finite-population laws; its
Lebesgue-density form is conditional on such a representation. The unrestricted
Gaussian matches the exact first two moments, retaining linkage and temporal
covariance and iid replicate blocks.
Only the likelihood integral is restricted to the cube, without renormalization
or a claim that restriction preserves moments. Singular covariance is allowed;
an ordinary density and the deep-coverage clauses require positive definiteness.

For valid positive coverages growing in every coordinate and frequencies converging
in the cube, the likelihood multiplied by `∏(c + 1)` converges to the Gaussian
density, and its ratio to that density at `D/c` converges to one. The proportionality
factor is independent of parameters. Estimates and nested likelihood-ratio
statistics use admissible parameter sets and are conditional on fitted maxima
and positive likelihoods. Selected approximation families have valid moment
sources at every admissible parameter. No existence,
consistency, or reference-distribution guarantee is asserted.

## Sources

- J. Terhorst, C. Schlötterer and Y. S. Song, "Multi-locus analysis of genomic time series data from experimental evolution", PLoS Genetics 11 (2015), e1005069, https://doi.org/10.1371/journal.pgen.1005069, equations (1)–(4), (10), and Methods. The normalized binomial-kernel limit specifies the deep-coverage approximation.
