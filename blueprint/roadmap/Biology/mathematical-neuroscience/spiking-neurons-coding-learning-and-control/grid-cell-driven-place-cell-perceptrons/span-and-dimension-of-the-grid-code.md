# Span and dimension of the grid code

This page concerns the linear geometry of a modular grid code. It asks which subspace of the space of grid-cell activity vectors the grid-like patterns span, and how large that subspace is.

**Setting.** Let $M$ grid modules have integer periods $\lambda=(\lambda_1,\dots,\lambda_M)$. A grid-like pattern is a vector $c\in\{0,1\}^{\lambda_1}\times\dots\times\{0,1\}^{\lambda_M}$ with exactly one active cell in each module. The set of all such patterns is $C_\lambda$. A vector $y\in\mathbb R^{\lambda_1}\times\dots\times\mathbb R^{\lambda_M}$ is written $y=(y_1,\dots,y_M)$, where the block of module $m$ is $y_m=(y_{m,1},\dots,y_{m,\lambda_m})$.

**Proposition.** $\operatorname{span}C_\lambda=\{y=(y_1,\dots,y_M):\ \sum_i y_{1,i}=\dots=\sum_i y_{M,i}\}$, so $\dim\operatorname{span}C_\lambda=\sum_m\lambda_m-M+1$.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix, Proposition 1, Equation (10), <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
