# Monomial rules for Gaussian integrals

Let $\varepsilon \sim N(0, \Sigma)$ on $\mathbb{R}^N$ with $\Sigma$ symmetric positive definite and $\Sigma = \Omega\Omega^\top$ its Cholesky decomposition ($\Omega$ lower triangular with strictly positive diagonal entries), and write $e_h$ for the unit vectors. For a function $G$ the *monomial rules* are

$$M_1(G) = \frac{1}{2N}\sum_{h=1}^N\bigl[G(\sqrt N\,\Omega e_h) + G(-\sqrt N\,\Omega e_h)\bigr],$$

$$M_2(G) = \frac{2}{2+N}G(0) + \frac{4-N}{2(2+N)^2}\sum_{h=1}^N\bigl[G(R\,\Omega e_h) + G(-R\,\Omega e_h)\bigr] + \frac{1}{(N+2)^2}\sum_{h<s}\ \sum_{\pm,\pm}G(\pm D\,\Omega e_h \pm D\,\Omega e_s),$$

with $R = \sqrt{2+N}$ and $D = \sqrt{(2+N)/2}$. They use $2N$ and $2N^2 + 1$ nodes.

The source presents $M_1$ and $M_2$ in its Section 5.3 and Appendix B, citing Stroud and Judd for the formulas, as rules for approximating $\mathbb{E}[G(\varepsilon)]$, together with Gauss–Hermite product rules.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. L. Judd, L. Maliar and S. Maliar, "Numerically stable and accurate stochastic simulation approaches for solving dynamic economic models", *Quantitative Economics* 2(2):173–210, 2011, <https://doi.org/10.3982/QE14>, Section 5.3 and Supplementary Material, Appendix B.3, equations (B.7)–(B.8).
