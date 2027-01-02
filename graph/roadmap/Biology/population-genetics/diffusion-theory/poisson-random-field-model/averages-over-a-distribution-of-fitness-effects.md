# Diffusion observables averaged over a distribution of fitness effects

Let $N$ be the population size, a positive integer, and $\theta\ge 0$ the scaled mutation rate.
Each new mutation draws a scaled selection coefficient $\sigma=2Ns$ from a probability law
$\mu$ on $\mathbb R$, where $s$ is the selection coefficient per generation.

## Frequency spectra

At frequency $0<x<1$, averaging the [Poisson random field density](prf-density.md) over $\mu$
gives the mean density of sites at which the derived allele has frequency $x$. In a sample of
$n$ gene copies, one can instead average the [expected number of sites](expected-sfs.md) with
$i$ derived copies. For each segregating class $1\le i<n$, that expectation is
[integrable in $\sigma$](../../../detecting-selection/distribution-of-fitness-effects/integrable-expected-sfs.md)
even for a finite measure of arbitrary mass. The
[mixture identity](../../../detecting-selection/distribution-of-fitness-effects/dfe-sfs-eq-integral-dfe-density.md)
equates the resulting spectrum with binomial sampling from the averaged density.

For example, take $\sigma=-T$ with $T$ gamma distributed, of shape $a>0$ and rate $r>0$.
The resulting distribution of fitness effects is a
[probability law](../../../detecting-selection/distribution-of-fitness-effects/is-probability-measure-gamma-dfe.md).
The [spectrum in this model](../../../detecting-selection/distribution-of-fitness-effects/dfe-sfs-gamma-dfe.md)
is an integral over the strength $T$.

## Fixation and population size

The [fixation rate](fixation-rate-of-the-poisson-random-field.md) $R_N(\sigma)$ is the expected
number of eventual fixations among mutations arising in $2N$ generations. As $N\to\infty$ at
fixed $\theta$ and $\sigma$, its limit is the [probability current](current-prf-density.md)
$\theta K_\sigma/2$, where $K_\sigma$ is
[Kimura's slope](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-slope.md).

The two averages to compare at fixed $\mu$ are

$$
\int_{\mathbb R} R_N(\sigma)\,d\mu(\sigma)
\quad\text{and}\quad
\int_{\mathbb R} \frac{\theta K_\sigma}{2}\,d\mu(\sigma).
$$

When varying $N$, distinguish fixing $\mu$ from fixing the law of $s$ and
[scaling it](../../../detecting-selection/distribution-of-fitness-effects/scaled-dfe.md) by $2N$.
If $-s$ has a gamma law with positive shape and rate,
[rescaling](../../../detecting-selection/distribution-of-fitness-effects/gamma-dfe-map-const-mul.md)
preserves the shape and divides the rate by $2N$. The
[gamma substitution-rate power law](../../../detecting-selection/distribution-of-fitness-effects/gamma-dfe-rate-limit.md)
concerns the [weak-selection model](../../../molecular-evolution/selected-origination-flux/weak-selection-rate.md)
per generation, not the finite-$N$ rate $R_N$.

## Depends on

- [Sawyer–Hartl Poisson random field density](prf-density.md)
- [Frequency density averaged over selection coefficients](../../../detecting-selection/distribution-of-fitness-effects/dfe-density.md)
- [Averaged site-frequency spectrum](../../../detecting-selection/distribution-of-fitness-effects/dfe-sfs.md)
- [Gamma distribution of fitness effects](../../../detecting-selection/distribution-of-fitness-effects/gamma-dfe.md)
- [Kimura's fixation probability](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md)
- [Fixation rate at fixed selection](fixation-rate-of-the-poisson-random-field.md)
- [Probability current of the Poisson random field](current-prf-density.md)

## Proof depends on

- [Bounds on the fixation probability](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-mem-icc.md)
- [Growth of Kimura's slope under strong positive selection](../fixation-and-absorption-in-the-wright-fisher-dif/kimura-slope-is-equivalent-two-mul.md)

## Expansion

Settle integrability for the density and both rates, and the population-size dependence of the mean rate.
Specify the weighting and finiteness conditions for [allele age](../allele-age-and-the-maruyama-effect/mean-age.md)
and [load](../sojourn-times-of-the-wright-fisher-diffusion/additive-path-functionals/mutation-and-substitution-loads-as-functionals.md).

## Sources

- S. A. Sawyer and D. L. Hartl, Population genetics of polymorphism and divergence, *Genetics* 132 (1992), 1161–1176, <https://doi.org/10.1093/genetics/132.4.1161>.
