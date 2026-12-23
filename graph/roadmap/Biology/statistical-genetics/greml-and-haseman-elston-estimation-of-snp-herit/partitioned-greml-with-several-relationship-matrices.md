# Partitioned GREML with several relationship matrices

Partition the SNPs into $K$ disjoint sets (chromosomes, genomic segments, or genic and intergenic
regions). For $n$ individuals let $Z_c$ be the real $n \times m_c$ genotype matrix of set $c$.
Each marker is indexed by its set and its column within that set. Write
$A_c = Z_c Z_c^\top / m_c$ for its set's [genetic relationship matrix](grm.md).

Let $X$ be a fixed real $n \times p$ design matrix and $\beta \in \mathbb R^p$ fixed coefficients.
On a probability space let $g_1,\dots,g_K,\varepsilon$ be square-integrable random $n$-vectors.
Assume that the cross-covariance matrices of $g_c$ and $g_d$ for $c \ne d$, and of $g_c$ and
$\varepsilon$ for every $c$, are zero. The partitioned mixed linear model is

$$y = X\beta + \sum_{c=1}^{K} g_c + \varepsilon, \qquad \operatorname{var}(g_c) = A_c \sigma_c^2, \quad \operatorname{var}(\varepsilon) = I_n \sigma_e^2,$$

where $I_n$ is the identity matrix. The phenotypic covariance and the fractions of a supplied
phenotypic variance $\sigma_P^2$ explained by each set are

$$\operatorname{var}(y) = V = \sum_{c=1}^{K} A_c \sigma_c^2 + I_n \sigma_e^2, \qquad h_c^2 = \sigma_c^2 / \sigma_P^2.$$

The formulas take real variance parameters. Division by zero gives zero, so an empty block has
$A_c = 0$ and at $\sigma_P^2 = 0$ the ratios are zero by convention. With no blocks only the
residual covariance remains. For a single block, $V$ is the [GREML covariance matrix](greml-cov.md).

## Remarks

The source's claims beyond the statement above.

The variance components are estimated jointly by REML. In the joint fit each $h_c^2$ is
conditional on the other sets; fitting one set at a time (the separate analysis,
$y = X\beta + g_c + \varepsilon$) inflates $h_c^2$ when SNPs in different sets are correlated,
for example through population structure. The paper uses the decomposition to regress $h_c^2$
on chromosome length and gene content. See Yang et al., Online Methods (partitioning by chromosome,
segment, and genic and intergenic regions) (not read; unverified).

## Sources

- J. Yang et al., *Genome partitioning of genetic variation for complex traits using common SNPs*, Nat. Genet. 43 (2011), 519–525. <https://doi.org/10.1038/ng.823> (PMCID: PMC4295936) Online Methods (partitioning by chromosome, segment, and genic and intergenic regions).
