# Sex-stratified tests are invariant to the X-inactivation coding

This page concerns the sex-stratified generalised linear model tests of X-chromosomal variants. It asks whether the Wald, score and likelihood-ratio tests of no genetic effect depend on whether each variant's female genotypes are coded as X-inactivated or not.

**Setting.** Take $k$ X-chromosomal variants observed in $n_f$ females and $n_m$ males with responses $Y_f$ and $Y_m$. For variant $j$, code the female genotypes $rr, rR, RR$ additively by $G_{f,j}$, equal to $0, 1, 2$ if the variant is not X-inactivated and to $0, 0.5, 1$ if it is, and by the dominance coding $G_{d,j}$, equal to $0, 1, 0$. Code the male genotypes $r, R$ by $G_{m,j}$, equal to $0, 1$. The choice between the two female additive codings of a variant is its X-inactivation coding. Write $G_f$, $G_d$ and $G_m$ for the matrices with columns $G_{f,j}$, $G_{d,j}$ and $G_{m,j}$. The sex-stratified generalised linear models with link $g$ are

$$\mathcal{M}_f:\ g(\mathbb{E}Y_f) = \beta_{0,f} + G_f\boldsymbol\beta_f + G_d\boldsymbol\beta_d, \qquad \mathcal{M}_m:\ g(\mathbb{E}Y_m) = \beta_{0,m} + G_m\boldsymbol\beta_m,$$

with scalar intercepts $\beta_{0,f}$ and $\beta_{0,m}$ and parameter vectors $\boldsymbol\beta_f$, $\boldsymbol\beta_d$ and $\boldsymbol\beta_m$ of length $k$. The null hypothesis $H_0: \boldsymbol\beta_f = \boldsymbol\beta_d = \boldsymbol\beta_m = 0$ says that every entry of these three vectors is zero, with the intercepts left free.

**Theorem.** The Wald, score and likelihood-ratio statistics for $H_0: \boldsymbol\beta_f = \boldsymbol\beta_d = \boldsymbol\beta_m = 0$ in the pair $\mathcal{M}_f$, $\mathcal{M}_m$ take the same value for every choice of the X-inactivation codings of the $k$ variants.

## Depends on

- [Equivalence of full and sex-stratified GLM tests](equivalence-of-full-and-sex-stratified-glm-tests.md)
- [Wald's test](../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-wald-statistic.md)
- [Rao's score test, known information](../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-score-statistic.md)
- [Wilks' theorem (simple null)](../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-two-mul-log-like.md)

## Proof depends on

None.

## Expansion

Changing a variant's X-inactivation coding halves or doubles one column of $G_f$, so the female design matrix $(\mathbf 1, G_f, G_d)$ of one coding is the other's times an invertible matrix, and the null design $\mathbf 1$ is unchanged. The male design does not depend on the coding. The Wald, score and likelihood-ratio statistics depend on a design only through the column spaces of the full and the null designs, which are the same for both codings. By [Equivalence of full and sex-stratified GLM tests](equivalence-of-full-and-sex-stratified-glm-tests.md), the same holds for the corresponding test in the full model with sex and gene-sex interaction terms. Section 3.2 of the source states the invariance for each variant on its own; the joint version for $k$ variants follows from the same Theorem 1 of Chen (2021), with a block-diagonal transformation of the female design.

## Sources

- Ruilin Bai and Bo Chen, *X-chromosome multilocus association studies for common and rare variants*, J. Comput. Biol. (2026, published online 12 November 2026). <https://doi.org/10.1177/15578666261502459> Section 3 (introduction and Section 3.2, Genotype Reparametrization, applying Theorem 1 of the authors' cited reference Chen 2021). Locators use the numbering of the preprint arXiv:2511.18948.
