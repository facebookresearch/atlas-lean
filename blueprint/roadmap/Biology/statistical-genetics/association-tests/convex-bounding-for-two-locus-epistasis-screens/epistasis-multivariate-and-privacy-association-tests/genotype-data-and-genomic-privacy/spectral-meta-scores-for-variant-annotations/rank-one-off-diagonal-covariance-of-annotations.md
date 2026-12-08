# Rank-one off-diagonal covariance of annotations

This page is about the covariance matrix of standardized functional annotation scores of variants. Each score is modelled as a two-component mixture over an unobserved functional status. The page asks what form the covariance between two distinct scores takes when the scores are conditionally independent given that status.

**Setting.** Let $Z_i = (Z_{i1},\dots,Z_{ik})$, $i = 1,\dots,m$, be i.i.d. vectors of $k$ functional annotation scores of variants, standardized so that $\mathbb E[Z_{ij}] = 0$ and $\operatorname{Var}(Z_{ij}) = 1$. Let $C_i \in \{0,1\}$ be the unobserved functional status of variant $i$, $\pi = P(C_i = 1) \in (0,1)$, and $\mu_{jl} = \mathbb E[Z_{ij} \mid C_i = l]$ for $l = 0, 1$. Each score is a two-component mixture $F_j = \pi F_{j1} + (1-\pi) F_{j0}$, where $F_j$ is the distribution of $Z_{ij}$ and $F_{jl}$ is its distribution given $C_i = l$, so

$$\mu_{j1} = -\frac{1-\pi}{\pi}\,\mu_{j0}, \qquad \mu_{j1} - \mu_{j0} = -\frac{1}{\pi}\,\mu_{j0}.$$

Let $Q$ be the covariance matrix of $Z_i$, let $\Sigma_l$ be the covariance matrix of $Z_i$ given $C_i = l$, and let $\mu_0 = (\mu_{10},\dots,\mu_{k0})$ be a row vector. Then

$$Q = \pi\,\Sigma_1 + (1-\pi)\,\Sigma_0 + R, \qquad R = \frac{1-\pi}{\pi}\,\mu_0^{\mathsf T}\mu_0 .$$

The indices $j_1, j_2 \in \{1,\dots,k\}$ label two of the scores. A leading eigenvector of a symmetric matrix is an eigenvector for its largest eigenvalue.

**Proposition.** If the scores are conditionally independent given $C_i$, then for $j_1 \neq j_2$
$$\operatorname{Cov}(Z_{ij_1}, Z_{ij_2}) = \frac{1-\pi}{\pi}\,\mu_{j_10}\,\mu_{j_20},$$
so the off-diagonal entries of $Q$ coincide with those of the matrix $R$, which has rank at most one. When $\mu_0 \neq 0$, $R$ has rank one and its leading eigenvector is proportional to $\mu_0$, hence to the vector $(\mu_{11} - \mu_{10},\dots,\mu_{k1} - \mu_{k0})$ of signed separations of the scores; the magnitudes of its entries are proportional to the separations $|\mu_{j1} - \mu_{j0}|$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The decomposition is the law of total covariance applied to the two-component mixture. Conditional independence kills the within-component covariances off the diagonal, which leaves the between-component term $R$.

## Sources

- I. Ionita-Laza, K. McCallum, B. Xu, J. D. Buxbaum, "A spectral approach integrating functional genomic annotations for coding and noncoding variants", Nature Genetics 48:214–220 (2016), Methods, section "Conditional independence among individual functional scores", Eq. (5), <https://doi.org/10.1038/ng.3477>, PMCID PMC4731313.
