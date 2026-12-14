# Additive-and-dominance genomic BLUP (DGBLUP)

Let $g$ be the vector of genotype means of $n$ individuals, $Q$ an $n \times c$ matrix of fixed covariates containing the intercept column (for example ones and principal components), $X \in \{0,1,2\}^{n\times m}$ the noncentered matrix of minor-allele counts at $m$ markers and $Z \in \{0,1\}^{n\times m}$ its heterozygosity indicators ($Z_{ij} = 1$ exactly when $X_{ij} = 1$). Each marker lies in one additive bin $k$ and in one dominance bin $l$, with variance components $\sigma_k^2 \ge 0$ and $\sigma_l^2 \ge 0$, and $\sigma_\varepsilon^2 \ge 0$. The random vectors $g, u, w, \varepsilon$ follow the **dominance GBLUP model** when

$$g = Q\delta + u + w + \varepsilon,\qquad u \sim N\Big(0, \sum_k G_k\sigma_k^2\Big),\quad w \sim N\Big(0, \sum_l D_l\sigma_l^2\Big),\quad \varepsilon \sim N(0, I\sigma_\varepsilon^2),$$

with $u$, $w$ and $\varepsilon$ independent and measurable, where $G_k = X_kX_k^\top/m_k$ and $D_l = Z_lZ_l^\top/m_l$ are the relationship kernels of the markers in the bins: the $(i,i')$ entry of the kernel of a set $s$ of markers is $\sum_{j\in s} Y_{ij}Y_{i'j}/|s|$, for $Y = X$ and $Y = Z$ respectively.

With one bin of each kind this is

$$g = Q\delta + u + w + \varepsilon,\qquad u \sim N(0, G\sigma_u^2),\quad w \sim N(0, D\sigma_w^2),\quad \varepsilon \sim N(0, I\sigma_\varepsilon^2),\qquad G = XX^\top/m,\quad D = ZZ^\top/m,$$

and setting $\sigma_w^2 = 0$ gives GBLUP.

## Related topics

- [Confounding of additive and dominance marker effects with two genotype classes](not-injective-of-two-genotype-classes.md): if at every marker at most two of the genotype classes $0, 1, 2$ occur in the sample (as in hybrids that all share one inbred parent), each column of $Z$ is affine in the corresponding column of $X$, and additive and dominance marker effects are not separately identifiable.

## Sources

- G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1) (2020), 215–230, <https://doi.org/10.1534/genetics.120.303025>, PMCID PMC7198274 (GBLUP, model (1), model (3) and the variance-partition formulas).
