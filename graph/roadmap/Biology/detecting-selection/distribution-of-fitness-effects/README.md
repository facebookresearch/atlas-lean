# Distribution of fitness effects

## A bound on the expected spectrum

- [Uniform bound on the expected site-frequency spectrum](abs-expected-sfs-le.md)

## Spectra under a distribution of fitness effects

- [Site-frequency spectrum under a distribution of fitness effects](dfe-sfs.md)
- [Frequency density averaged over a distribution of fitness effects](dfe-density.md)
- [Integrability of the expected spectrum in the selection coefficient](integrable-expected-sfs.md)
- [Mixture identity](dfe-sfs-eq-integral-dfe-density.md)
- [Spectrum under a point-mass DFE is the single-selection spectrum](dfe-sfs-dirac.md)
- [DFE spectrum is additive in the measure](dfe-sfs-add-measure.md)
- [DFE spectrum is homogeneous in the measure](dfe-sfs-smul-measure.md)

## The gamma DFE

- [Gamma distribution of fitness effects](gamma-dfe.md)
- [Gamma DFE is a probability measure](is-probability-measure-gamma-dfe.md)
- [No mutation is beneficial under the gamma DFE](gamma-dfe-ioi-zero.md)
- [Mean selection coefficient under the gamma DFE](integral-id-gamma-dfe.md)
- [Variance of the selection coefficient under the gamma DFE](variance-id-gamma-dfe.md)
- [Rescaling a gamma DFE divides its rate](gamma-dfe-map-const-mul.md)
- [Fraction of strongly deleterious mutations](gamma-dfe-real-iio.md)
- [Fraction of mutations in a strength interval under the gamma DFE](gamma-dfe-real-ico.md)
- [Site-frequency spectrum under the gamma DFE](dfe-sfs-gamma-dfe.md)

## The Poisson likelihood of the spectrum

- [Likelihood of independent Poisson counts](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/README.md#likelihood-of-independent-poisson-counts)
- [Derivative of the Poisson log-likelihood](has-fderiv-at-poisson-log-lik.md)
- [Score equations](score-eq-zero-of-is-max-on.md)
- [Profile maximum in the mutation parameter](poisson-log-lik-le-profile.md)

## Substitution rates under a distribution of fitness effects

In the F-based model, let $k_N$ be the substitution rate at effective population size $N$
and $u>0$ the mutation rate. For a gamma distribution with fixed shape $a>0$ and rate $r>0$,
write $y=4N|s|$ for the scaled strength of a deleterious effect $s$. As $N$ grows,
the weight $e^{-ry/(4N)}$ increases to one for each fixed $y>0$. The remaining factor
$y^a/(e^y-1)$ behaves like $y^{a-1}$ at zero and decays exponentially at infinity.
For example, at $a=0.4$ and $r=2$ the limiting value of $N^a k_N/u$ is about $0.9414$.

Historical background: T. Ohta, *Slightly deleterious mutant substitutions in evolution*,
Nature 246 (1973), pp. 96–98, doi:10.1038/246096a0 (not read; unverified).

- [Monotonicity of the deleterious F-based rate model](nearly-neutral-theory-substitution-rate-decrease.md)
- [Scaled integral for the gamma-DFE substitution rate](gamma-dfe-rate-integral.md)
- [The Hurwitz zeta factor in the gamma-DFE substitution rate](gamma-dfe-rate-factor.md)
- [Gamma-DFE power law for the F-based substitution rate](gamma-dfe-rate-limit.md)
- [Adaptive proportion from a full distribution of fitness effects](adaptive-proportion-from-a-full-dfe.md)
- [Full-DFE model of polymorphism and divergence counts](full-dfe-model-of-polymorphism-and-divergence-counts.md)
- [Gamma-DFE power law for the nonsynonymous-to-synonymous diversity ratio](gamma-dfe-power-law-for-the-nonsynonymous-diversity-ratio.md)
- [Gamma-plus-lethal DFE and the among-species ratio of N_e](gamma-plus-lethal-dfe-and-the-among-species-ratio-of-ne.md)
- [Derived-allele accumulation ratio](derived-allele-accumulation-ratio/README.md)

## The derived-allele accumulation ratio `R_{X/Y}`

- [Expected counts in the $R_{X/Y}$ statistic and their neutral expectation](accumulation-ratio-spec.md)

## Gamma-plus-lethal DFE and the among-species ratio of the effective size

- [Gamma DFE with mean strength and shape](gamma-dfeof-mean.md)
- [The gamma DFE with mean strength is a probability law](is-probability-measure-gamma-dfeof-mean.md)
- [Mean of the gamma DFE with mean strength](integral-id-gamma-dfeof-mean.md)
- [Variance of the gamma DFE with mean strength](variance-id-gamma-dfeof-mean.md)
- [The gamma DFE determines its shape and rate](eq-of-gamma-dfe-eq.md)
- [The gamma DFE with mean strength determines its shape and mean](gamma-dfeof-mean-inj.md)
- [Gamma-plus-lethal DFE](gamma-lethal-dfe.md)
- [Pure gamma model](gamma-lethal-dfe-zero.md)
- [Mass of the non-lethal mutations](gamma-lethal-dfe-univ.md)
- [The gamma-plus-lethal DFE is finite](is-finite-measure-gamma-lethal-dfe.md)
- [The gamma-plus-lethal parameters are determined by the DFE](gamma-lethal-dfe-inj.md)
- [Spectrum under the gamma-plus-lethal DFE](dfe-sfs-gamma-lethal-dfe.md)
- [Fixation under ever stronger purifying selection](tendsto-kimura-fixation-at-bot.md)
- [Strongly deleterious mutations leave no polymorphism](tendsto-expected-sfs-at-bot.md)
- [Lethal class as a limit](tendsto-dfe-sfs-add-dirac-at-bot.md)
- [Scaled DFE](scaled-dfe.md)
- [Mean of the scaled coefficient](integral-id-scaled-dfe.md)
- [Ratio of drift power](integral-id-scaled-dfe-div.md)
- [Scaling the gamma DFE](scaled-dfe-gamma-dfeof-mean.md)
- [Scaling the gamma-plus-lethal DFE](scaled-dfe-gamma-lethal-dfe.md)
- [Shared DFE: equal lethal fractions and shapes, and the ratio of `Nₑ`](eq-and-div-eq-of-scaled-dfe-eq.md)
- [Shared DFE, pure gamma model](eq-and-div-eq-of-scaled-dfe-eq-gamma-dfe.md)
- [Different shapes rule out a shared DFE](not-exists-scaled-dfe-eq-of-ne.md)
- [Neutral diversity](expected-sfs-zero-two-one.md)
- [Neutral diversity tracks `Nₑ`](expected-sfs-zero-two-one-div.md)
- [Nonsynonymous-to-synonymous diversity ratio](diversity-ratio.md)
- [`π_N / π_S` does not depend on the mutation rate](diversity-ratio-eq.md)
- [Lethal mutations lower `π_N / π_S` by the factor `1 - p`](diversity-ratio-gamma-lethal-dfe.md)
