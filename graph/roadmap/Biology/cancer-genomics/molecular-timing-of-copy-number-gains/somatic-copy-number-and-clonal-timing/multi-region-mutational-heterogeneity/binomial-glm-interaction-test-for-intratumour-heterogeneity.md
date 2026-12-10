# Binomial GLM interaction test for intratumour heterogeneity

With the read counts of the
[purity-adjusted heterogeneity index](purity-adjusted-heterogeneity-index-for-multi-region-sequencing.md),
for a tumour with at least two genes, model $X_{ij}$ by quasi-binomial moments with depth $n_{ij}$, a dispersion $\varphi \ge 1$ fixed across fits and success probability

$$\pi_{ij} = \operatorname{logit}^{-1}\!\big(\alpha_i + \beta_j + \gamma_{ij}\big), \qquad E[X_{ij}] = n_{ij}\,\pi_{ij}, \qquad \operatorname{Var} X_{ij} = \varphi\, n_{ij}\,\pi_{ij}(1-\pi_{ij}),$$

where $\alpha_i$ is the average frequency of gene $i$, $\beta_j$ is the common shift of all gene
frequencies in sample $j$ (from tumour cellularity), and $\gamma_{ij}$ is the deviation of gene $i$
in sample $j$ from that additive trend, under the sum-to-zero constraints $\sum_j \beta_j = 0$, $\sum_j \gamma_{ij} = 0$ for each $i$ and $\sum_i \gamma_{ij} = 0$ for each $j$. With $g \cdot b$ observations and $g + b - 1$ identifiable
main-effect parameters, at most $(g-1)(b-1)$ interaction terms are identifiable. The tumour is
called heterogeneous by the likelihood ratio test of

$$H_0:\ \gamma_{ij} = 0 \text{ for all } i, j,$$

referred to a $\chi^2$ distribution with $(g-1)(b-1)$ degrees of freedom after scaling the deviance
by a fixed dispersion factor; a gene-specific test uses interaction terms for that gene only, and
$p$-values across tumours are corrected by the Benjamini–Hochberg procedure.

## Sources

- L. R. Yates, M. Gerstung, S. Knappskog, C. Desmedt, G. Gundem, P. Van Loo, T. Aas,
  L. B. Alexandrov, D. Larsimont, H. Davies, et al., "Subclonal diversification of primary breast
  cancer revealed by multiregion sequencing", Nature Medicine 21 (2015) 751-759, Online Methods,
  "Measuring heterogeneity in targeted capture data", part (iv), "Testing for heterogeneity",
  <https://doi.org/10.1038/nm.3886> (PMC4500826).
