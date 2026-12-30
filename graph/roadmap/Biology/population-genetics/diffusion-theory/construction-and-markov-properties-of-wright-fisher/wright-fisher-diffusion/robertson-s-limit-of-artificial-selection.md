# Robertson's limit of artificial selection

Fix a diploid population size $N$ (a positive real parameter) and an initial
allele frequency $0 < p < 1$.
For a real genic selection coefficient $s$, put $\sigma = 2Ns$ and write
$u_\sigma(p)$ for [Kimura's fixation probability](kimura-fixation.md), with
$u_0(p) = p$. The expected change in allele frequency up to absorption is
$u_\sigma(p) - p$. The first-generation response here means the initial drift
per generation, $s\,p(1-p)$, in the [diffusion model](generator.md).

For fixed $p$, the weak-selection expansion and the ratio of total to first-generation response are

$$u_\sigma(p) = p + \sigma\, p(1 - p) + O(\sigma^2) \qquad (\sigma \to 0),$$

$$\frac{u_{2Ns}(p) - p}{s\, p(1 - p)} \longrightarrow 2N \qquad (s \to 0,\ s \ne 0).$$

For an additive trait with genotypic values $a,0,-a$ for two, one and zero copies
of the allele, respectively, where $a$ is real, the corresponding changes in the
mean are $2a(u_{2Ns}(p)-p)$ and $2as\,p(1-p)$. Their ratio also tends to $2N$ if
$a \ne 0$; if $a = 0$, both changes vanish. At either boundary $p \in \{0,1\}$,
$u_\sigma(p) = p$ for every $\sigma$ and neither ratio is defined.

For a [Wright–Fisher diffusion](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
with scaled coefficient $\sigma$ and initial frequency $p$, the
[additive variance](../../../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/add-var-biallelic.md)
$2x(1-x)a^2$ at frequency $x$ is almost surely zero from some finite time onwards.

## Depends on

- [Kimura's fixation probability](kimura-fixation.md)
- [Backward generator of the Wright–Fisher diffusion with selection](generator.md)
- [Martingale problem for the Wright–Fisher diffusion](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Allele frequencies at a biallelic locus](../../../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/biallelic-freq.md)
- [Genotypic values at a biallelic locus](../../../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/biallelic-value.md)
- [Mean genotypic value](../../../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/mean-value.md)
- [Additive genetic variance](../../../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/add-var.md)
- [Big O along a filter](../../../../../Analysis/asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md)

## Proof depends on

- [Kimura's fixation probability, process form](../../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-fixation.md)
- [Absorption in finite time](../../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md)
- [Additive variance at a biallelic locus](../../../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/add-var-biallelic.md)
- [Fixation probability at frequency zero](kimura-fixation-zero-right.md)
- [Fixation probability at frequency one](kimura-fixation-one-right.md)
- [Derivative of Kimura's fixation probability at neutrality](../../selection-and-dominance-in-kimura-s-fixation-pro/has-deriv-at-kimura-fixation-sigma-zero.md)
- [The punctured slope criterion](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-as-limits-of-divided-differences/the-punctured-slope-criterion.md)
- [Taylor's theorem with the Lagrange remainder](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (2019 edition), Section IX.9, p. 449, "Genetic drift" (Robertson (1960) applied Kimura's fixation probabilities to predict the limiting phenotype under selection). The expansion is derived here.
