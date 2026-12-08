# Expected admixed heterozygosity for independent, identically distributed sources

In the setting of [admixed heterozygosity](admixed-heterozygosity-as-a-quadratic-form.md), let the source frequency vectors $p_1, \dots, p_K$ be independent and identically distributed random vectors in $\Delta^{J-1}$ (no rank condition is assumed), and fix $\gamma \in \Delta^{K-1}$. Then

$$\mathbb E[H_{\mathrm{adm}}(\gamma)] = \mathbb E[H_1] + \Big(1 - \sum_{k=1}^{K}\gamma_k^2\Big)\sum_{j=1}^{J}\operatorname{Var}[p_{1j}] ,$$

so $\mathbb E[H_{\mathrm{adm}}(\gamma)] \ge \mathbb E[H_k]$ for every $k$, and over $\gamma \in \Delta^{K-1}$ the expectation attains its maximum $\mathbb E[H_1] + (1 - 1/K)\sum_j \operatorname{Var}[p_{1j}]$ at $\gamma = (1/K, \dots, 1/K)$.

In particular, if each $p_k$ has the symmetric [Dirichlet distribution](../../../../Probability/distributions/continuous/dirichlet-distribution/dirichlet-law/dirichlet-measure.md) with all $J$ parameters equal to $\bar\alpha > 0$, then

$$\mathbb E[H_k] = \Big(1 - \frac1J\Big)\Big(1 - \frac{1}{J\bar\alpha + 1}\Big), \qquad \mathbb E[H_{\mathrm{adm}}(\gamma)] = \Big(1 - \frac1J\Big)\Big(1 - \frac{\sum_k \gamma_k^2}{J\bar\alpha + 1}\Big).$$

## Depends on

- [Admixed heterozygosity as a quadratic form](admixed-heterozygosity-as-a-quadratic-form.md)
- [Pairwise FST in terms of heterozygosities](pairwise-fst-in-terms-of-heterozygosities.md)
- [Dirichlet distribution](../../../../Probability/distributions/continuous/dirichlet-distribution/dirichlet-law/dirichlet-measure.md)

## Proof depends on

## Expansion

Write $\mu_j = \mathbb E[p_{1j}]$ and $v_j = \operatorname{Var}[p_{1j}]$. By independence, $\mathbb E[p_{kj} p_{\ell j}] = \mu_j^2$ for $k \ne \ell$, while $\mathbb E[p_{kj}^2] = v_j + \mu_j^2$. Expanding $\bar p_j^2$ and using $(\sum_k \gamma_k)^2 = 1$ gives $\mathbb E[\sum_j \bar p_j^2] = \sum_j (\mu_j^2 + v_j \sum_k \gamma_k^2)$, while $\mathbb E[H_1] = 1 - \sum_j (\mu_j^2 + v_j)$. The bound holds because $\sum_k \gamma_k^2 \le 1$ on the simplex, and the maximum because $\sum_k \gamma_k^2 \ge 1/K$ by the Cauchy–Schwarz inequality, with equality at the uniform vector. For the symmetric Dirichlet distribution, $\mu_j = 1/J$ and $v_j = (J-1)/(J^2(J\bar\alpha + 1))$.

## Sources

- S. M. Boca, L. Huang and N. A. Rosenberg, "On the heterozygosity of an admixed population", *Journal of Mathematical Biology* 81 (2020), 1217–1250, <https://doi.org/10.1007/s00285-020-01531-9>; locators refer to the author manuscript [PMC7710588](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/), [Appendix 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#APP3):
    - in the subsection [IID allele frequency vectors](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#S21): [Proposition 13](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#P139), with the identity displayed [here](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#M207), whose proof uses only Equation 8; [Corollary 14](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#P142); and [Corollary 15](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#P144), with the maximizer and maximal value displayed [here](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#M217) and [here](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#M218);
    - in the subsection [IID allele frequency vectors from a symmetric Dirichlet distribution](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#S22): the symmetric Dirichlet [moments](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#M222) and [Corollary 16](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#P148), with its formulas displayed [here](https://pmc.ncbi.nlm.nih.gov/articles/PMC7710588/#M225).
