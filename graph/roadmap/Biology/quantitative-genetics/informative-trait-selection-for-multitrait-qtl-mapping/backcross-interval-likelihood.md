# Backcross interval-mapping likelihood

At a candidate position $x$ between two markers, let $p_{ig}(x)$ be the [conditional probability](backcross-qtl-genotype-probabilities.md) of genotype $g\in\{0,1\}$ at a single quantitative trait locus (QTL) for individual $i$, given that individual's two marker genotypes. Use only marker classes of positive probability.

Consider $n\ge 1$ independent backcross individuals with observed phenotypes $y_1,\ldots,y_n\in\mathbb R$. Given the QTL genotype $g$ and both marker genotypes, the phenotype has a normal distribution with mean $\mu_g\in\mathbb R$ and common variance $v>0$. Write $\varphi_v(t)=(2\pi v)^{-1/2}\exp(-t^2/(2v))$.

The likelihood of the phenotype data conditional on the marker data is

$$L_x(\mu_0,\mu_1,v)=\prod_{i=1}^n\left[\sum_{g=0}^1 p_{ig}(x)\,\varphi_v(y_i-\mu_g)\right].$$

## Depends on

- [Conditional QTL genotype probabilities in a backcross](backcross-qtl-genotype-probabilities.md)
- [Marginal density of a Gaussian location mixture](../../../Probability/bayesian-statistics/empirical-bayes-and-tweedie-s-formula/gaussian-mixture-density.md)

## Sources

- K. W. Broman and S. Sen, *A Guide to QTL Mapping with R/qtl*, Springer (2009), §4.2.1, pp. 80–82 (conditional density and likelihood). DOI 10.1007/978-0-387-92125-9.
