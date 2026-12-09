# Alpha model of effect size versus frequency

This page defines the alpha model. The model is a one-parameter description of how the squared effect sizes of the causal variants of a polygenic trait depend on their allele frequency. The page also says what that parameter implies about the heritability that rare and common variants contribute.

Let a polygenic trait be $z = \sum_{l=1}^{L} \beta_l (g_{l,m} + g_{l,p}) + e$. Here $L$ is the number of independent loci, $\beta_l$ is the allelic effect at locus $l$, $g_{l,m}, g_{l,p} \in \{0, 1\}$ are the maternal and paternal genotypes, and $e$ is environmental noise, normally distributed and centered at zero. Let a causal variant have effect size $\beta$ and derived-allele frequency $x \in (0, 1)$. Write $\mathbb{E}[\,\cdot \mid x]$ for the mean over causal variants at frequency $x$. A biallelic variant at Hardy–Weinberg equilibrium contributes additive variance $2x(1 - x)\beta^2$.

**Definition.** The **alpha model** posits

$$\mathbb{E}[\beta^2 \mid x] \;\propto\; \big(x(1 - x)\big)^{\alpha}$$

for a single parameter $\alpha \in \mathbb{R}$. Since a biallelic variant at Hardy–Weinberg equilibrium contributes additive variance $2x(1 - x)\beta^2$, the expected heritability contributed per variant is

$$\mathbb{E}[2x(1 - x)\beta^2 \mid x] \;\propto\; \big(x(1 - x)\big)^{1 + \alpha}.$$

Hence $\alpha = 0$ means effect sizes independent of frequency (common variants contribute more heritability), $\alpha = -1$ means every variant contributes the same expected heritability regardless of frequency, and $\alpha < 0$ means rare variants have larger effects, the signature expected under negative selection on trait-affecting alleles.

## Depends on

- [Additive variance at a biallelic locus](../../fisher-s-decomposition-of-genetic-variance/add-var-biallelic.md)

## Proof depends on

- [Additive variance at a biallelic locus](../../fisher-s-decomposition-of-genetic-variance/add-var-biallelic.md)

## Expansion

The alpha model is a statistical summary rather than a population-genetic model: it fits only the mean of $\beta^2$ given frequency. Estimates across many human traits are consistently negative, roughly in $[-0.5, -0.2]$, which rules out fully neutral architectures and pleiotropic models in which selection on variants is unrelated to their effect on the focal trait. The fitted $\alpha$ depends both on the distribution of fitness effects of new mutations and on how effect sizes scale with selection: in simulations, with effect sizes $\mathbb{E}[\beta^2 \mid s] \propto s^{2\tau}$ (the model of Eyre-Walker), the estimate approaches $-2\tau$ as the distribution of fitness effects becomes highly leptokurtic. Different selection models (direct stabilizing selection, pleiotropic stabilizing selection, apparent stabilizing selection, directional selection) can produce similar $\alpha$ while implying different architectures, so $\alpha$ alone does not identify the mode of selection.

## Sources

- E. M. Koch and S. R. Sunyaev, "Maintenance of complex trait variation: classic theory and modern data", *Frontiers in Genetics* 12 (2021), 763363, the section on alpha models, <https://doi.org/10.3389/fgene.2021.763363> (PMC8636146).
