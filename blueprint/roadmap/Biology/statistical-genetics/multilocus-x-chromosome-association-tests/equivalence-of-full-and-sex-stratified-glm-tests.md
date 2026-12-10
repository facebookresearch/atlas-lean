# Equivalence of full and sex-stratified GLM tests

This page compares two ways of testing X-chromosomal genetic covariates. One fits a single generalised linear model with sex and gene-sex interaction terms. The other fits separate models for females and for males. The question is whether the Wald, score and likelihood-ratio tests of no genetic effect agree between the two.

**Setting.** Take $n_f$ females and $n_m$ males with responses $Y = (Y_f, Y_m)$, where $Y_f$ has length $n_f$ and $Y_m$ has length $n_m$. Take a covariate matrix $X = (X_f, X_m)$ of $p$ genetic covariates, which are codings of $k$ X-chromosomal variants. Here $X_f$ is $n_f \times p$ and $X_m$ is $n_m \times p$. Let $S$ be the sex indicator, $0$ for females and $1$ for males. Consider the generalised linear model with link $g$

$$\mathcal{M}:\ g(\mathbb{E}Y) = \beta_0 + \beta_S S + X\boldsymbol\beta_1 + (XS)\boldsymbol\beta_2, \qquad XS = \begin{pmatrix} 0 \\ X_m \end{pmatrix}.$$

In this model, $\mathbb{E}Y$ is the mean of $Y$, the $0$ in $XS$ is the $n_f \times p$ zero matrix, $\beta_0$ and $\beta_S$ are scalar parameters, and $\boldsymbol\beta_1$ and $\boldsymbol\beta_2$ are parameter vectors of length $p$.

The sex-stratified models are $\mathcal{M}_f: g(\mathbb{E}Y_f) = \beta_{0,f} + X_f\boldsymbol\beta_f$ and $\mathcal{M}_m: g(\mathbb{E}Y_m) = \beta_{0,m} + X_m\boldsymbol\beta_m$. They have scalar intercepts $\beta_{0,f}$ and $\beta_{0,m}$ and parameter vectors $\boldsymbol\beta_f$ and $\boldsymbol\beta_m$ of length $p$.

$H_0$ denotes the null hypothesis under test. $H_0: \boldsymbol\beta_1 = \boldsymbol\beta_2 = 0$ is the hypothesis that every entry of $\boldsymbol\beta_1$ and of $\boldsymbol\beta_2$ is zero, with $\beta_0$ and $\beta_S$ left free. Likewise, $H_0: \boldsymbol\beta_f = \boldsymbol\beta_m = 0$ says that every entry of $\boldsymbol\beta_f$ and of $\boldsymbol\beta_m$ is zero, with the intercepts left free.

**Theorem.** The Wald, score and likelihood-ratio tests of $H_0: \boldsymbol\beta_1 = \boldsymbol\beta_2 = 0$ in $\mathcal{M}$ coincide with those of $H_0: \boldsymbol\beta_f = \boldsymbol\beta_m = 0$ in the pair of sex-stratified models.

## Depends on

- [Wald's test](../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-wald-statistic.md)
- [Rao's score test, known information](../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-score-statistic.md)
- [Wilks' theorem (simple null)](../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-two-mul-log-like.md)

## Proof depends on

None.

## Expansion

The theorem holds because $\mathcal{M}$ is a reparametrisation of fitting the two sexes separately. The columns $(\mathbf 1, S, X, XS)$ span the same space as $(\mathbf 1_f, \mathbf 1_m, X_f \oplus 0, 0 \oplus X_m)$, the likelihood factorises over sexes, and the null hypotheses correspond.

## Sources

- Ruilin Bai and Bo Chen, *X-chromosome multilocus association studies for common and rare variants*, J. Comput. Biol. (2026, published online 12 November 2026). <https://doi.org/10.1177/15578666261502459> Section 3, Theorem 1 (proof in Appendix A). Locators use the numbering of the preprint arXiv:2511.18948.
