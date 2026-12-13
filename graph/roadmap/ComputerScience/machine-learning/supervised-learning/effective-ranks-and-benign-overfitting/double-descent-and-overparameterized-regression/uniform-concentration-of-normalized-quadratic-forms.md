# Uniform concentration of normalized quadratic forms

Let $Z_1, \dots, Z_n$ be i.i.d. random vectors in $\mathbb{R}^d$ whose entries are i.i.d. with mean $0$, variance $1$ and $|Z_i(k)| \le C d^{2/(8+m)}$ for some $m > 0$, where $c \le d/n \le C$ as in (A.1) of the [high-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md). Let $\Sigma$ be a symmetric positive semidefinite $d \times d$ matrix with $\|\Sigma\|_{\mathrm{op}} \le 1$, and let $\theta = \tfrac12 - \tfrac{2}{8+m}$. Then for $d$ large enough, with probability at least $1 - d^{-2}$,

$$
\max_{i, j} \left| \frac{Z_i^\top \Sigma Z_j}{d} - \delta_{ij} \frac{\operatorname{Tr}(\Sigma)}{d} \right| \le d^{-\theta} \log^{0.51} d,
$$

where $\delta_{ij}$ is the Kronecker delta.

## Depends on

- [High-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md)

## Proof depends on

None.

## Expansion

- A settling source for this bound in published form: the published supplement's Proposition A.1, or another refereed statement of it.

## Sources

- T. Liang and A. Rakhlin, Supplement to *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), <https://doi.org/10.1214/19-AOS1849SUPP>; read in the authors' version, arXiv:1808.00387v2 (2019), numbering and page numbers of that version: Appendix A, Proposition A.1 (adapted from Lemma A.3 of El Karoui (2010)), p. 23.
- N. El Karoui, *The spectrum of kernel random matrices*, The Annals of Statistics 38(1) (2010), 1–50, <https://doi.org/10.1214/08-AOS648>, Lemma A.3.
