# Heterozygosity of an admixed population

Fix $J \ge 2$ categories (allelic types) and $K \ge 2$ source frequency vectors $p_1, \dots, p_K$ in the probability simplex $\Delta^{J-1}$, with $p_k = (p_{k1}, \dots, p_{kJ})$. The heterozygosity of source $k$ is

$$H_k = 1 - \sum_{j=1}^{J} p_{kj}^2 ,$$

and for $k, \ell \in \{1, \dots, K\}$

$$C_{k\ell} = 1 - p_k \cdot p_\ell = 1 - \sum_{j=1}^{J} p_{kj}\, p_{\ell j}$$

is the probability that a draw from $p_k$ and an independent draw from $p_\ell$ fall in different categories, so $C_{kk} = H_k$. For admixture fractions $\gamma = (\gamma_1, \dots, \gamma_K) \in \Delta^{K-1}$, the admixed frequencies are $\bar p_j = \sum_k \gamma_k p_{kj}$ and the admixed heterozygosity is $H_{\mathrm{adm}}(\gamma) = 1 - \sum_j \bar p_j^2$. These definitions apply to arbitrary source vectors.

**Source model.** The source states the decomposition below inside its admixture model ([Section 2.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#S6)). The paper [lists categories present in at least one source](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#P7). In that model, no two sources are fixed for the same allelic type, no two sources are identical, and no source vector is a linear combination of the others. The source expresses this as the condition that the $J \times K$ matrix $P$ with columns $p_1, \dots, p_K$ ([Equation 6](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#FD6)) has rank $K$, so $J \ge K$.

**Decomposition.** Under the source model, for every $\gamma \in \Delta^{K-1}$,

$$H_{\mathrm{adm}}(\gamma) = \sum_{k=1}^{K} \gamma_k^2 H_k + 2\sum_{k<\ell} \gamma_k \gamma_\ell C_{k\ell} = \gamma^\top A\, \gamma, \qquad A = (C_{k\ell})_{k,\ell=1}^{K} = \mathbf 1\mathbf 1^\top - P^\top P.$$

**Pairwise fixation index.** Let $k \ne \ell$ with $C_{k\ell} > 0$, that is, $p_k$ and $p_\ell$ are not both concentrated on one and the same category. Pooling the two sources with equal weights gives the heterozygosity $H_T = (H_k + H_\ell + 2C_{k\ell})/4 > 0$. With $H_S = (H_k + H_\ell)/2$, the fixation index $F_{k\ell} = (H_T - H_S)/H_T$ satisfies

$$F_{k\ell} = \frac{2C_{k\ell} - H_k - H_\ell}{2C_{k\ell} + H_k + H_\ell}, \qquad C_{k\ell} = \frac{H_k + H_\ell}{2}\cdot\frac{1 + F_{k\ell}}{1 - F_{k\ell}} \quad (F_{k\ell} < 1).$$

If $F_{k\ell} = 1$, then $H_k = H_\ell = 0$: the two sources are concentrated on different categories and $C_{k\ell} = 1$.

## Depends on

## Proof depends on

## Expansion

The expansion below uses only the definitions. So the identity $H_{\mathrm{adm}}(\gamma) = \gamma^\top A\gamma$ with $A = \mathbf 1\mathbf 1^\top - P^\top P$ also holds for arbitrary source vectors in $\Delta^{J-1}$, without the source model. That algebraic extension is derived here; it is not a statement of the source. Omitting a category with zero frequency in every source leaves the dot products, heterozygosities and column rank unchanged. Rank $K$ already excludes two sources fixed for the same type, since two such sources would equal the same point mass. Expanding $\sum_j \bar p_j^2 = \sum_{k,\ell} \gamma_k \gamma_\ell\, p_k \cdot p_\ell$ and using $(\sum_k \gamma_k)^2 = 1$ gives $H_{\mathrm{adm}} = \sum_{k,\ell} \gamma_k \gamma_\ell (1 - p_k \cdot p_\ell) = \gamma^\top A \gamma$. The weights $\gamma_k = \gamma_\ell = 1/2$ give $H_T$; the source writes this form in the proof of its Corollary 9, for the pair $1, 2$. The formula for $H_T$ shows that $H_T > 0$ exactly when $C_{k\ell} > 0$, since $C_{k\ell} = 0$ only when $p_k$ and $p_\ell$ are the same point mass. Substituting $H_T$ and $H_S$ into $F_{k\ell}$ gives the first formula, whose denominator is $4H_T$, and solving it for $C_{k\ell}$ gives the second. $F_{k\ell} = 1$ forces $H_k + H_\ell = 0$.

## Sources

- S. M. Boca, L. Huang and N. A. Rosenberg, "On the heterozygosity of an admixed population", *Journal of Mathematical Biology* 81 (2020), 1217–1250, <https://doi.org/10.1007/s00285-020-01531-9>; locators refer to the author manuscript [PMC7710588](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/):
    - Definition 1 ([Section 2.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#S3));
    - Definition 2 and [Equation 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#FD1) ([Section 2.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#S4)), where excluding two sources fixed for the same allelic type keeps the denominator of $F_{k\ell}$ nonzero ([paragraph](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#P14));
    - Equations [2](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#FD2)–[4](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#FD4) and the text after Equation 4 ([Section 2.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#S5)), which uses the same exclusion for $C_{k\ell} > 0$;
    - the model assumptions, [Equation 6](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#FD6) and [Equation 7](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#FD7) ([Section 2.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#S6), paragraphs [22](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#P22)–[23](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#P23));
    - Equations [8](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#FD8)–[9](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#FD9) ([Section 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#S7));
    - the quadratic form $\gamma' A \gamma$ and [Equation 11](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#FD13), $A = \mathbf 1\mathbf 1' - P'P$ ([Section 3.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#S9), used again in [Appendix 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#APP1));
    - $H_T = (H_1 + H_2 + 2C_{12})/4$ in the proof of Corollary 9 ([Appendix 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#APP2), [paragraph](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#P132)).
