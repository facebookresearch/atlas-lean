# Stabilizing selection is underdominant per locus

This page asks how Gaussian stabilizing selection on an additive polygenic trait acts on the frequency of a single causal allele when the selection is centered at the population mean. It also asks how the strength of that selection depends on the allele's effect size.

Let a polygenic trait be $z = \sum_{l=1}^{L} \beta_l (g_{l,m} + g_{l,p}) + e$. Here $L$ is the number of independent loci, $\beta_l$ is the allelic effect at locus $l$, $g_{l,m}, g_{l,p} \in \{0, 1\}$ are the maternal and paternal genotypes, and $e$ is environmental noise, normally distributed and centered at zero. An individual with trait value $z$ has fitness $w(z)$. In the Gaussian fitness function below, $M$ is the population mean of $z$ and $V_S > 0$ is the width of the fitness function, which sets the strength of selection. A causal allele at one locus has effect $\beta$ and frequency $x \in (0, 1)$. The quantity $\Delta x$ is its change in frequency over one generation, and $s_{ud}$ is the selection coefficient of the allele under this model, written with the subscript $ud$ because the selection takes an underdominant form.

**Proposition.** With Gaussian fitness $w(z) = \exp(-(M - z)^2 / (2V_S))$ centered at the population mean $M$, a causal allele with effect $\beta$ at frequency $x$ changes on average by

$$\mathbb{E}[\Delta x] \approx s_{ud}\, x(1 - x)(1 - 2x), \qquad s_{ud} = -\frac{\beta^2}{2V_S},$$

where $s_{ud}$ is the selection coefficient of the heterozygote for a rare allele (genotype fitnesses $w_k \approx 1 + s_{ud}(k - 2x)^2$ for $k$ copies). This is an underdominant form in which the minor allele is always disfavored and selection strength grows with $\beta^2$. Large-effect alleles are thus kept at low frequency, giving a negative relationship between $\beta^2$ and $x(1-x)$, that is, $\alpha < 0$ in the [Alpha model of effect size versus frequency](alpha-model-of-effect-size-versus-frequency.md).

## Depends on

- [Gaussian stabilizing fitness](../../continuum-of-alleles-model-of-mutation-and-stabi/fitness.md)
- [Directional selection, overdominance and underdominance at one locus](../../../population-genetics/selection-migration-and-transmission/one-locus-selection-dynamics/one-locus-viability-selection-regimes.md)
- [Alpha model of effect size versus frequency](alpha-model-of-effect-size-versus-frequency.md)

## Proof depends on

- [Gaussian stabilizing fitness](../../continuum-of-alleles-model-of-mutation-and-stabi/fitness.md)
- [Directional selection, overdominance and underdominance at one locus](../../../population-genetics/selection-migration-and-transmission/one-locus-selection-dynamics/one-locus-viability-selection-regimes.md)

## Expansion

The underdominant form arises because, with the population mean at the optimum, stabilizing selection acts on the variance the locus contributes, which is largest at $x = 1/2$, so selection always pushes the allele toward the nearer boundary.

Correction of the source: Koch and Sunyaev's Eq. (1) prints $\mathbb{E}[\Delta x] \approx s_{ud}\, x(1-x)(\tfrac12 - x)$ with the same $s_{ud}$, which is half the value derived from the stated model: $\bar w = 1 + 2s_{ud}\,x(1-x)$ and $\mathbb{E}[\Delta x] = \tfrac{x(1-x)}{2\bar w}\tfrac{d\bar w}{dx}$.

## Sources

- E. M. Koch and S. R. Sunyaev, "Maintenance of complex trait variation: classic theory and modern data", *Frontiers in Genetics* 12 (2021), 763363, Eq. (1), in the discussion of direct stabilizing selection on a single trait (Figure 1A), <https://doi.org/10.3389/fgene.2021.763363> (PMC8636146).
