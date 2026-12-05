# Unbiased gene diversity estimator from linear allele-frequency estimators

Take the setting, the deterministic weights $w$ (in $[0, 1]$ and summing to one), the linear allele-frequency estimator $\breve p_i$, the weighted mean kinship coefficient $\rho_2$ and the estimator $\breve H$ of the [kinship-corrected gene diversity estimator](kinship-corrected-gene-diversity-estimator.md), with $n \ge 1$ individuals of any positive integer ploidies, inbreeding and relatedness, under its identity-by-descent model.

**Proposition 1.** For every allele $i$, $\mathbb{E}[\breve p_i] = p_i$ and

$$\mathbb{E}\big[\breve p_i^{\,2}\big] = p_i^2 + \rho_2\,p_i(1 - p_i),$$

so $\mathbb{E}\big[1 - \sum_{i=1}^I \breve p_i^{\,2}\big] = (1 - \rho_2) H$. Hence, when $\rho_2 < 1$, $\breve H$ is an unbiased estimator of $H$.

## Special cases

For sample-proportion weights this gives the unbiasedness of $\tilde H$ when $\bar\Phi_2<1$. For the minimum-variance weights it gives the unbiasedness of $\tilde H_{\mathrm{BLUE}}$ when $K$ is positive definite, the weights lie in $[0,1]$ and $\kappa_2<1$. Minimizing $\rho_2$ minimizes $\operatorname{Var}(\breve p_i)=\rho_2\,p_i(1-p_i)$, the variance of the estimated allele frequency.

## Depends on

- [Kinship-corrected gene diversity estimator](kinship-corrected-gene-diversity-estimator.md)

## Proof depends on

- [The identity-by-descent model and fixed weights](kinship-corrected-gene-diversity-estimator.md), for expanding the second moment into pairs of sampled copies.

## Expansion

A copy drawn uniformly from individual $j$ and one drawn uniformly and independently from individual $k$ are IBD with probability $\Phi_{jk}$; if IBD they are of the same type, and otherwise their types are independent draws from $(p_i)$. Hence $\mathbb{E}[X_j(i) X_k(i)] = \Phi_{jk}\,p_i + (1 - \Phi_{jk})\,p_i^2$, and summing with the weights $w_j w_k$, which add up to one, gives the second moment (the source's Eq. A1). Summing $p_i^2 + \rho_2 p_i(1-p_i)$ over $i$ gives $\sum_i p_i^2 + \rho_2 H$, so the expectation of $1 - \sum_i \breve p_i^{\,2}$ is $(1-\rho_2)H$, and dividing by $1 - \rho_2$ gives the unbiasedness.

## Sources

- A. M. Harris and M. DeGiorgio, "An unbiased estimator of gene diversity with improved variance for samples containing related and inbred individuals of any ploidy", G3: Genes, Genomes, Genetics 7(2) (2017) 671–691, Methods (unbiasedness of $\breve p_i$ after Eq. 5), Proposition 1 (Eq. 6), Corollaries 2 and 3, and Appendix, proofs of Proposition 1 (Eq. A1) and Corollaries 2 and 3, <https://doi.org/10.1534/g3.116.037168>, PMCID PMC5295611.
