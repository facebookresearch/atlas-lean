# Asymptotic independence of ridge screening and biomarker–treatment interaction tests

**Setting.** Let $\mu$ be a probability law of one subject's treatment $T$, biomarkers $X = (X_1,\dots,X_m)$ and outcome $Y$, all real, measurable and square-integrable; a sample of size $n$ consists of $n$ independent draws from $\mu$. Write $Z = (T, X_1,\dots,X_m)^\top$ for the stage 1 design and $V_j = (X_j, T, X_jT)^\top$ for the stage 2 design of biomarker $j$ (neither has an intercept), $\Sigma = E(ZZ^\top)$ and $G_j = E(V_jV_j^\top)$. With $\mathbf Z$, $\mathbf V_j$ and $\mathbf Y$ the sample's design matrices and outcomes, the stage 1 ridge estimate is $\widehat{\boldsymbol\delta}^{\lambda} = (\mathbf Z^\top\mathbf Z + 2\lambda_n I)^{-1}\mathbf Z^\top\mathbf Y$, the solution of the normal equations of $\tfrac12\sum_i (Y_i - Z_i^\top\boldsymbol\delta)^2 + \lambda_n\|\boldsymbol\delta\|_2^2$ (every coordinate, treatment included, is penalized), and the stage 2 estimate is $\widehat{\boldsymbol\beta}_j = (\mathbf V_j^\top\mathbf V_j)^{-1}\mathbf V_j^\top\mathbf Y$, with interaction coordinate $\widehat\beta_{X_j\times T}$; a singular matrix is inverted as $0$.

**Theorem.** Suppose that, for some $\boldsymbol\delta \in \mathbb R^{m+1}$ and $\sigma > 0$, $E(Y - Z^\top\boldsymbol\delta \mid Z) = 0$ and $E\{(Y - Z^\top\boldsymbol\delta)^2 \mid Z\} = \sigma^2$ almost surely, that $\det\Sigma \ne 0$, and that $\lambda_n \ge 0$ with $\lambda_n/n^{1/2} \to \lambda_0 \ge 0$. Then, for the Gaussian law $\gamma$ on $\mathbb R^{m+1}$ with mean $-2\lambda_0\Sigma^{-1}\boldsymbol\delta$ and covariance $\sigma^2\Sigma^{-1}$,

$$n^{1/2}\big(\widehat{\boldsymbol\delta}^{\lambda} - \boldsymbol\delta\big) \xrightarrow{d} \gamma .$$

If moreover, for a biomarker $j$, $T$ is independent of the whole vector $X$, $E(T) = 0$ or $E(X_j) = 0$, and, for some $\boldsymbol\beta_j = (\beta_{X_j}, \beta_{T_j}, \beta_{X_j\times T})^\top$ with $\beta_{X_j\times T} = 0$ and some $\tau > 0$, $E(Y - V_j^\top\boldsymbol\beta_j \mid V_j) = 0$ and $E\{(Y - V_j^\top\boldsymbol\beta_j)^2 \mid V_j\} = \tau^2$ almost surely, with $\det G_j \ne 0$, then

$$\Big(n^{1/2}\big(\widehat{\boldsymbol\delta}^{\lambda} - \boldsymbol\delta\big),\ n^{1/2}\,\widehat\beta_{X_j\times T}\Big) \xrightarrow{d} \Gamma$$

for a Gaussian law $\Gamma$ on $\mathbb R^{m+1}\times\mathbb R$ whose first marginal is $\gamma$ and whose second coordinate has mean $0$ and variance $\tau^2 (G_j^{-1})_{33}$; under $\Gamma$ the $X_j$ coordinate of the first component and the second component have covariance $0$ and are independent. With $\lambda_n = 0$ this is the unpenalized case.

## Sources

- Jixiong Wang, Ashish Patel, James M. S. Wason and Paul J. Newcombe, "Two-stage penalized regression screening to detect biomarker–treatment interactions in randomized clinical trials", *Biometrics* 78 (2022), 141–150, <https://doi.org/10.1111/biom.13424>. Numbering as in the preprint arXiv:2004.12028v2, <https://arxiv.org/abs/2004.12028v2>: Section 2.3 (ridge stage 1 model) and Section 2.4 (Theorem 1, Lemma 1, Corollary 1).
