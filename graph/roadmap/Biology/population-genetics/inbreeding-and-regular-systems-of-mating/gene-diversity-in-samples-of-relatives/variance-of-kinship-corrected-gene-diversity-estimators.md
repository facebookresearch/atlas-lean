# Variance of kinship-corrected gene diversity estimators

Use the deterministic weights $w$ and allele-frequency estimates $\breve p_i$ from the [identity-by-descent model](kinship-corrected-gene-diversity-estimator.md). The numerator $1-\sum_i\breve p_i^{\,2}$ is defined for every allowed value of $\rho_2$. The [unbiased](unbiased-gene-diversity-estimator-from-linear-allele-frequency-estimators.md) corrected estimator $\breve H$ is defined only for $\rho_2<1$. Besides the pairwise kinship $\Phi_{jk}$, let $\Phi_{jkj'}$ be the probability that three alleles drawn one each from $j, k, j'$ are all IBD, $\Phi_{jkj'k'}$ the probability that four alleles drawn one each from $j, k, j', k'$ are all IBD, and $\Phi_{jk,j'k'}$ the joint probability that the alleles from $j$ and $k$ are IBD and the alleles from $j'$ and $k'$ are IBD (individuals not necessarily distinct). Define the weighted mean coefficients

$$\rho_2 = \sum_{j,k} w_j w_k \Phi_{jk}, \quad \rho_3 = \sum_{j,k,j'} w_j w_k w_{j'} \Phi_{jkj'}, \quad \rho_4 = \sum_{j,k,j',k'} w_j w_k w_{j'} w_{k'} \Phi_{jkj'k'}, \quad \rho_{2,2} = \sum_{j,k,j',k'} w_j w_k w_{j'} w_{k'} \Phi_{jk,j'k'} .$$

**Proposition 4.** For any such weights, the variance of the numerator $1 - \sum_i \breve p_i^{\,2}$ is

$$\operatorname{Var}\Big[1 - \sum_{i=1}^I \breve p_i^{\,2}\Big] = \rho_{2,2} - \rho_2^2 + 2(\rho_2^2 - \rho_4)\sum_i p_i^2 + 4(2\rho_4 + \rho_2 - 2\rho_3 - \rho_{2,2})\sum_i p_i^3 + (3\rho_{2,2} + 8\rho_3 - 6\rho_4 - 4\rho_2 - \rho_2^2)\Big(\sum_i p_i^2\Big)^2 ,$$

with no condition on $\rho_2$. When $\rho_2 < 1$, the estimator $\breve H$ is defined and

$$\operatorname{Var}[\breve H] = \frac{1}{(1 - \rho_2)^2}\operatorname{Var}\Big[1 - \sum_{i=1}^I \breve p_i^{\,2}\Big];$$

when $\rho_2 = 1$, $\breve H$ and its variance are not defined.

The variances of $\tilde H$ and $\tilde H_{\mathrm{BLUE}}$ are the cases of the two choices of weights in the linked definition.

## Depends on

- [Kinship-corrected gene diversity estimator](kinship-corrected-gene-diversity-estimator.md)

## Proof depends on

- [The identity-by-descent model and fixed weights](kinship-corrected-gene-diversity-estimator.md), for conditioning four sampled copies on their identity classes and averaging over their types.
- [Unbiased gene diversity estimator from linear allele-frequency estimators](unbiased-gene-diversity-estimator-from-linear-allele-frequency-estimators.md), for the second moment $\mathbb{E}[\breve p_i^{\,2}]$ used in the variance and covariance terms (Appendix, abbreviated proof of Proposition 4, Eq. A1).

## Expansion

The variance requires $\mathbb{E}[\breve p_i^4]$ and $\mathbb{E}[\breve p_i^2 \breve p_{i'}^2]$, i.e. joint probabilities that four allele draws carry given types. Conditioning on the 15 identity-by-descent states of four alleles (Gillois, Cockerham) writes each such probability as a polynomial in $p_i$, $p_{i'}$ whose coefficients are linear in the pair, trio, quartet and pair-of-pairs kinship coefficients; weighting by $w_j w_k w_{j'} w_{k'}$ and summing turns these into $\rho_2, \rho_3, \rho_4, \rho_{2,2}$. For samples in which no individual is related to more than one other, the source treats $\rho_3$, $\rho_4$, $\rho_{2,2}$ and $\rho_2^2$ as negligible against $\rho_2$ and uses the approximation $\operatorname{Var}[1 - \sum_i \breve p_i^{\,2}] \approx 4\rho_2[\sum_i p_i^3 - (\sum_i p_i^2)^2]$ (Eq. 11); it is an approximation, not part of the proposition.

## Sources

- A. M. Harris and M. DeGiorgio, "An unbiased estimator of gene diversity with improved variance for samples containing related and inbred individuals of any ploidy", G3: Genes, Genomes, Genetics 7(2) (2017) 671–691, definitions of $\rho_2, \rho_3, \rho_4, \rho_{2,2}$ and Proposition 4 (Eqs. 9–11), <https://doi.org/10.1534/g3.116.037168>, PMCID PMC5295611.
- M. DeGiorgio, I. Jankovic and N. A. Rosenberg, "Unbiased estimation of gene diversity in samples containing related individuals: exact variance and arbitrary ploidy", Genetics 186 (2010) 1367–1387, Appendix B (the sample-proportion case).
