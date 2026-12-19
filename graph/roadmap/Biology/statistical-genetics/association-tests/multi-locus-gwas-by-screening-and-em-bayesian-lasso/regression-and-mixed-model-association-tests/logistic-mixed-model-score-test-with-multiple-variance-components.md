# Logistic mixed-model score test with multiple variance components

Let $n \ge 1$ individuals have binary phenotypes $y_i\in\{0,1\}$, covariate rows $X_i\in\mathbb{R}^{1\times p}$ (the covariate matrix $X$ has an intercept column of ones) and genotypes $G_i$ at a tested variant, and let $V_1,\dots,V_K$ ($K \ge 1$) be known positive-semidefinite $n\times n$ relatedness matrices (for example a genetic relationship matrix plus household and sampling-cluster indicator matrices). In the logistic mixed model the $y_i$ are conditionally independent given random effects $b$, with

$$\operatorname{logit}(\pi_i)=X_i\alpha+G_i\beta+b_i,\qquad b\sim N\Bigl(0,\sum_{k=1}^K\tau_kV_k\Bigr),$$

where $\pi_i=\Pr(y_i=1\mid X_i,G_i,b_i)$. The null model $\operatorname{logit}(\pi_{i0})=X_i\alpha+b_i$ is fit once, by penalized quasi-likelihood: with $v_{i0}=\pi_{i0}(1-\pi_{i0})$, $W=\operatorname{diag}\{v_{i0}\}$ and working vector $\tilde Y_i=X_i\alpha+b_i+v_{i0}^{-1}(y_i-\pi_{i0})$, each iteration takes one full AI-REML step for $\tau_1,\dots,\tau_K$ in the working linear mixed model

$$\tilde Y=X\alpha+b+\varepsilon,\qquad \varepsilon\sim N(0,W^{-1}),$$

then updates $\hat\alpha$ by generalized least squares and $\hat b$ by its best linear prediction, and recomputes $\tilde Y$. Suppose the iteration converges to a fit $(\hat\alpha,\hat b,\hat\tau)$, with nonnegative variance components along the run and at the limit, and with the generalized least-squares matrix at the limit and the average-information matrices along the run and at the limit nonsingular. Let $\hat\pi_0$ be the fitted null probabilities, $\hat\Sigma=\hat W^{-1}+\sum_k\hat\tau_kV_k$ and

$$\hat P=\hat\Sigma^{-1}-\hat\Sigma^{-1}X(X^\top\hat\Sigma^{-1}X)^{-1}X^\top\hat\Sigma^{-1}.$$

Then:

1. the fit solves $\hat\alpha=(X^\top\hat\Sigma^{-1}X)^{-1}X^\top\hat\Sigma^{-1}\tilde Y$ and $\hat b=\bigl(\sum_k\hat\tau_kV_k\bigr)\hat P\tilde Y$, and $\hat PX=0$ and $\hat P\hat\Sigma\hat P=\hat P$;
2. for every genotype vector $G$ with $G^\top\hat PG>0$, the score for $H_0:\beta=0$, the derivative at $\beta=0$ of the log-probability of the observed phenotypes given $\alpha=\hat\alpha$ and $b=\hat b$, is

$$T=G^\top(y-\hat\pi_0)=G^\top\hat P\tilde Y;$$

3. the response $X\hat\alpha+b+\varepsilon$ of the working model, with $b\sim N\bigl(0,\sum_k\hat\tau_kV_k\bigr)$ and $\varepsilon\sim N(0,\hat W^{-1})$ independent, has law $N(X\hat\alpha,\hat\Sigma)$; under this working Gaussian law of $\tilde Y$, the statistic $G^\top\hat P\tilde Y$ has variance $\widehat{\operatorname{Var}}(T\mid H_0)=G^\top\hat PG$ and $T^2/(G^\top\hat PG)$ has the $\chi^2_1$ distribution; no exact finite-sample law of $T$ for binary phenotypes is asserted;
4. $G^\top\hat PG=\sum_{i,j}G_i\hat P_{ij}G_j$, a quadratic form in the matrix $\hat P$, which is shared by all variants.

## Proof sketch

Penalized quasi-likelihood linearizes the logit link around the current fit, so each iteration is a linear mixed model with heteroscedastic residual variance $W^{-1}$; this is what lets binary traits keep the right mean–variance relation, unlike a linear mixed model applied directly to 0/1 outcomes, whose residual variance cannot depend on the fitted probability. $\hat P$ is the REML projection that removes the fixed covariates, so $G^\top\hat PG$ is the variance of the covariate-adjusted score. Multiple components let the model absorb population structure, cryptic relatedness and shared environment at once.

## Remarks

The source's claims beyond the statement above. On the cost of the per-variant step, Chen et al. write: "The test for each genetic variant involves a vector-matrix-vector multiplication and an inner product calculation for two vectors, and thus the score test step has complexity of O(qn² + qn), where q is the total number of genetic variants tested." (Material and Methods, "Logistic Mixed Models and Score Tests").

## Related topics

- [SAIGE logistic mixed-model association tests](../../skat-variance-component-test/mixed-model-set-based-and-ehr-association-tests/saige-logistic-mixed-model-tests/README.md): SAIGE later replaces the exact quadratic form $G^\top\hat PG$ by a variance-ratio approximation to scale to biobanks.

## Sources

- H. Chen, C. Wang, M. P. Conomos et al., *Control for population structure and relatedness for binary traits in genetic association studies via logistic mixed models*, The American Journal of Human Genetics 98 (2016), 653–666, <https://doi.org/10.1016/j.ajhg.2016.02.012> (PMCID: PMC4833218). Material and Methods, "Logistic Mixed Models and Score Tests" (Equation 1 and the score-test formulas), and Appendix A.
