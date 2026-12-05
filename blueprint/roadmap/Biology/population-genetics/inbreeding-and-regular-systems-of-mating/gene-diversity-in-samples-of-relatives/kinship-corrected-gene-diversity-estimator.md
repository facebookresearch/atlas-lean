# Kinship-corrected gene diversity estimator

**Setting.** A locus has $I \ge 1$ alleles with population frequencies $p_1, \dots, p_I \in [0,1]$, $\sum_i p_i = 1$, and gene diversity $H = 1 - \sum_{i=1}^I p_i^2$. A sample has $n \ge 1$ individuals; individual $k$ has ploidy $m_k$, a positive integer, and $X_k(i) = \frac{1}{m_k}\sum_{t=1}^{m_k} A_{kt}(i)$ is the fraction of its allele copies that are of type $i$, where $A_{kt}(i)$ is $1$ if copy $t$ of individual $k$ is of type $i$ and $0$ otherwise. For individuals $j, k$, not necessarily distinct, the kinship coefficient $\Phi_{jk}$ is the probability that an allele copy drawn uniformly from $j$ and one drawn uniformly and independently from $k$ are identical by descent (IBD), and $K = (\Phi_{jk})$ is the symmetric $n \times n$ kinship matrix. In the *identity-by-descent model*, copies that are IBD are of the same type, and copies in different IBD classes carry independent types drawn from $(p_i)$.

**Definition.** Fix deterministic weights $w_1, \dots, w_n$, chosen without reference to the observed types, with $0 \le w_k \le 1$ and $\sum_{k=1}^n w_k = 1$. The linear allele-frequency estimator is

$$\breve p_i = \sum_{k=1}^n w_k X_k(i), \qquad i = 1, \dots, I,$$

and the weighted mean kinship coefficient is $\rho_2 = \sum_{j=1}^n \sum_{k=1}^n w_j w_k \Phi_{jk} = w^{\mathsf T} K w$, which lies in $[0, 1]$. When $\rho_2 < 1$, the kinship-corrected gene diversity estimator is

$$\breve H = \frac{1}{1 - \rho_2}\Big(1 - \sum_{i=1}^I \breve p_i^{\,2}\Big);$$

it is not defined when $\rho_2 = 1$.

## Two choices of weights

The weights $w_k = m_k / \sum_j m_j$ give the sample proportion $\hat p_i$ and $\bar\Phi_2 = \sum_{j,k} m_j m_k \Phi_{jk} / (\sum_x m_x)^2$. They give the corrected diversity estimate $\tilde H$ when $\bar\Phi_2<1$.

For positive definite $K$, the weights $w = K^{-1}\mathbf 1 / (\mathbf 1^{\mathsf T} K^{-1} \mathbf 1)$ are the [unique minimizers](../../../statistical-genetics/association-tests/two-stage-genome-wide-association-designs/correlated-fixed-effect-summary-blue.md) of $w^{\mathsf T} K w$ among real weights summing to one, with minimum $\kappa_2 = 1 / (\mathbf 1^{\mathsf T} K^{-1} \mathbf 1)$. When these weights also lie in $[0,1]$, they give the best linear unbiased estimator $\tilde p_i$ of the allele frequency. The corresponding diversity estimator $\tilde H_{\mathrm{BLUE}}$ requires $\kappa_2<1$ as well.

## Depends on

None. The general statistic uses the observed fractions, specified kinship coefficients and fixed weights above.

## Proof depends on

None for the definition. The result about the optional minimum-variance weights is linked above.

## Sources

- A. M. Harris and M. DeGiorgio, "An unbiased estimator of gene diversity with improved variance for samples containing related and inbred individuals of any ploidy", G3: Genes, Genomes, Genetics 7(2) (2017) 671–691, Introduction (Eq. 1) and Methods: Eq. (5) and the definition of $A_{kt}^{(i)}$ and $m_k$, Proposition 1 (Eq. 6 and $\rho_2$), Corollary 2 (Eq. 7), the definition of the BLUE and Corollary 3 (Eq. 8), <https://doi.org/10.1534/g3.116.037168>, PMCID PMC5295611.
