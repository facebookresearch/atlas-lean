# Admixed heterozygosity is at least the smallest source heterozygosity

In the setting of [admixed heterozygosity](admixed-heterozygosity-as-a-quadratic-form.md), for arbitrary source vectors $p_1, \dots, p_K \in \Delta^{J-1}$ (the source model of that page is not assumed), let $H_m = \min_k H_k$. For every $\gamma \in \Delta^{K-1}$,

$$H_{\mathrm{adm}}(\gamma) \ge H_m ,$$

with equality at each vertex of the simplex that puts all weight on a source $k$ with $H_k = H_m$. Thus no admixture is less heterozygous than its least heterozygous source.

## Depends on

- [Admixed heterozygosity as a quadratic form](admixed-heterozygosity-as-a-quadratic-form.md)
- [Pairwise FST in terms of heterozygosities](pairwise-fst-in-terms-of-heterozygosities.md)

## Proof depends on

- [Wahlund effect](../../f-statistics/patterson-s-f-statistics/het-sub-le-het-total.md)

## Expansion

Fix a category $j$ and apply the Wahlund effect with weights $c_k = \gamma_k$ and frequencies $q_k = p_{kj}$: $\sum_k \gamma_k\, 2p_{kj}(1 - p_{kj}) \le 2\bar p_j(1 - \bar p_j)$. Summing over $j$ and using $\sum_j p_{kj} = \sum_j \bar p_j = 1$ gives $\sum_k \gamma_k H_k \le H_{\mathrm{adm}}(\gamma)$, and $\sum_k \gamma_k H_k \ge H_m$ because the weights are nonnegative and sum to one. At the vertex for source $k$, $\bar p = p_k$ and $H_{\mathrm{adm}} = H_k$. Boca, Huang and Rosenberg argue instead from the decomposition, in which every term is at least $H_m$ times its weight.

## Sources

- S. M. Boca, L. Huang and N. A. Rosenberg, "On the heterozygosity of an admixed population", *Journal of Mathematical Biology* 81 (2020), 1217–1250, <https://doi.org/10.1007/s00285-020-01531-9>; locators refer to the author manuscript [PMC7710588](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/): [Section 3.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#S8), [Proposition 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#P30) and its proof, within the admixture model of Section 2.4; the [tie remark](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#P32); and the [closing paragraph of Section 3.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#P34), which obtains the bound for mixtures of arbitrary populations from the Wahlund principle.
