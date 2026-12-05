# Bias of the uncorrected gene diversity estimator in samples of relatives

Take the setting, the deterministic weights $w$, the linear allele-frequency estimator $\breve p_i$ and the weighted mean kinship coefficient $\rho_2$ of the [kinship-corrected gene diversity estimator](kinship-corrected-gene-diversity-estimator.md), under its identity-by-descent model, with $n \ge 2$ individuals, and let

$$\hat H(\breve p) = \frac{n}{n-1}\Big(1 - \sum_{i=1}^I \breve p_i^{\,2}\Big).$$

With $n$ unrelated haploid individuals and the sample-proportion weights $w_k = 1/n$, this is the Nei–Roychoudhury estimator for a sample of $n$ allele copies.

**Proposition 5.** The bias of $\hat H(\breve p)$ as an estimator of $H$ is

$$\operatorname{Bias}\big[\hat H(\breve p)\big] = \mathbb{E}\big[\hat H(\breve p)\big] - H = \frac{1 - n\rho_2}{n-1}\,H .$$

When $H > 0$ the bias vanishes if and only if $\rho_2 = 1/n$, and once $\rho_2 > 1/n$ the estimator is biased downwards in proportion to $H$. For $n$ unrelated haploid individuals with $w_k = 1/n$, $\Phi_{kk} = 1$ and $\Phi_{jk} = 0$ for $j \ne k$, so $\rho_2 = 1/n$ and the bias vanishes.

## Depends on

- [Kinship-corrected gene diversity estimator](kinship-corrected-gene-diversity-estimator.md)

## Proof depends on

- [Unbiased gene diversity estimator from linear allele-frequency estimators](unbiased-gene-diversity-estimator-from-linear-allele-frequency-estimators.md)

## Expansion

By the linked unbiasedness result, $\mathbb{E}\big[1 - \sum_i \breve p_i^{\,2}\big] = (1-\rho_2)H$, so $\mathbb{E}[\hat H(\breve p)] = \frac{n(1-\rho_2)}{n-1}H$, and subtracting $H$ gives the bias.

## Sources

- A. M. Harris and M. DeGiorgio, "An unbiased estimator of gene diversity with improved variance for samples containing related and inbred individuals of any ploidy", G3: Genes, Genomes, Genetics 7(2) (2017) 671–691, Introduction (Eq. 2, the estimator for $n$ allele copies without related or inbred individuals) and Proposition 5 with its proof (Eq. 12 for the bias, Eq. 13 for the estimator), <https://doi.org/10.1534/g3.116.037168>, PMCID PMC5295611.
