# Pairwise FST in terms of heterozygosities

This page is about the fixation index between two source populations at one locus, computed by pooling the two sources with equal weights. It asks how this index relates to the heterozygosities of the two sources and to the probability that one draw from each source gives different allelic types.

Fix $J \ge 2$ categories (allelic types) and $K \ge 2$ source frequency vectors $p_1, \dots, p_K$ in the probability simplex $\Delta^{J-1}$, with $p_k = (p_{k1}, \dots, p_{kJ})$. The heterozygosity of source $k$ is

$$H_k = 1 - \sum_{j=1}^{J} p_{kj}^2 ,$$

and for $k, \ell \in \{1, \dots, K\}$

$$C_{k\ell} = 1 - p_k \cdot p_\ell = 1 - \sum_{j=1}^{J} p_{kj}\, p_{\ell j}$$

is the probability that a draw from $p_k$ and an independent draw from $p_\ell$ fall in different categories, so $C_{kk} = H_k$. For $k \ne \ell$, $H_T$ is the heterozygosity $1 - \sum_j \big((p_{kj} + p_{\ell j})/2\big)^2$ of the population formed by pooling sources $k$ and $\ell$ with equal weights, $H_S = (H_k + H_\ell)/2$ is the mean heterozygosity of the two sources, and the fixation index between them is $F_{k\ell} = (H_T - H_S)/H_T$.

**Lemma.** Let $k \ne \ell$ with $C_{k\ell} > 0$, that is, $p_k$ and $p_\ell$ are not both concentrated on one and the same category. Pooling the two sources with equal weights gives the heterozygosity $H_T = (H_k + H_\ell + 2C_{k\ell})/4 > 0$. With $H_S = (H_k + H_\ell)/2$, the fixation index $F_{k\ell} = (H_T - H_S)/H_T$ satisfies

$$F_{k\ell} = \frac{2C_{k\ell} - H_k - H_\ell}{2C_{k\ell} + H_k + H_\ell}, \qquad C_{k\ell} = \frac{H_k + H_\ell}{2}\cdot\frac{1 + F_{k\ell}}{1 - F_{k\ell}} \quad (F_{k\ell} < 1).$$

If $F_{k\ell} = 1$, then $H_k = H_\ell = 0$: the two sources are concentrated on different categories and $C_{k\ell} = 1$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Pooling the two sources with equal weights gives the frequencies $(p_{kj} + p_{\ell j})/2$, and expanding the sum of their squares gives $H_T = (H_k + H_\ell + 2C_{k\ell})/4$; the source writes this form in the proof of its Corollary 9, for the pair $1, 2$. The formula for $H_T$ shows that $H_T > 0$ exactly when $C_{k\ell} > 0$, since $C_{k\ell} = 0$ only when $p_k$ and $p_\ell$ are the same point mass. Substituting $H_T$ and $H_S$ into $F_{k\ell}$ gives the first formula, whose denominator is $4H_T$, and solving it for $C_{k\ell}$ gives the second. $F_{k\ell} = 1$ forces $H_k + H_\ell = 0$.

## Sources

- S. M. Boca, L. Huang and N. A. Rosenberg, "On the heterozygosity of an admixed population", *Journal of Mathematical Biology* 81 (2020), 1217–1250, <https://doi.org/10.1007/s00285-020-01531-9>; locators refer to the author manuscript [PMC7710588](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/):
    - Definition 2 and [Equation 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#FD1) ([Section 2.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#S4)), where excluding two sources fixed for the same allelic type keeps the denominator of $F_{k\ell}$ nonzero ([paragraph](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#P14));
    - Equations [2](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#FD2)–[4](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#FD4) and the text after Equation 4 ([Section 2.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#S5)), which uses the same exclusion for $C_{k\ell} > 0$;
    - $H_T = (H_1 + H_2 + 2C_{12})/4$ in the proof of Corollary 9 ([Appendix 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#APP2), [paragraph](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#P132)).
