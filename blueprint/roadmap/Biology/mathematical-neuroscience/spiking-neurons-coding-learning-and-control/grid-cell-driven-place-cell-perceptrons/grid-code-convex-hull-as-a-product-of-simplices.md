# Grid-code convex hull as a product of simplices

This page describes the shape of the convex hull of the grid-like patterns of a modular grid code. The structure of this polytope controls which sets of patterns a perceptron can separate.

**Setting.** Let $M$ grid modules have integer periods $\lambda=(\lambda_1,\dots,\lambda_M)$. A grid-like pattern is a vector $c\in\{0,1\}^{\lambda_1}\times\dots\times\{0,1\}^{\lambda_M}$ with exactly one active cell in each module. The set of all such patterns is $C_\lambda$. Its convex hull is the set of all convex combinations $\sum_i\alpha_i c_i$, with $c_i\in C_\lambda$, $\alpha_i\ge0$ and $\sum_i\alpha_i=1$. For each $m$, $\Delta_{\lambda_m}$ is the $(\lambda_m-1)$-dimensional simplex in $\mathbb R^{\lambda_m}$. It is the convex hull of the $\lambda_m$ unit vectors $(1,0,\dots,0),\dots,(0,\dots,0,1)$.

**Proposition.** The convex hull of $C_\lambda$ is the product of simplices $\Delta_{\lambda_1}\times\dots\times\Delta_{\lambda_M}$, a polytope of dimension $\sum_m\lambda_m-M$ whose vertices are exactly the patterns.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix, Proposition 3, <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
