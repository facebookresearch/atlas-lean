# Vuong likelihood-ratio test for non-nested models

For two competing parametric models fitted by quasi-maximum likelihood, the normalized log-likelihood ratio is asymptotically standard normal when both models are equally close to the truth in Kullback–Leibler distance, yielding a directional model-selection test.

**Setting.** Let $Z_i$ be i.i.d. with law $G$, and let $\{f(\cdot,\theta)\}$ and $\{h(\cdot,\gamma)\}$ be two parametric models with quasi-MLEs $\hat\theta_n,\hat\gamma_n$ converging to pseudo-true values $\theta_*,\gamma_*$. Put $\ell_i=\log f(Z_i,\hat\theta_n)-\log h(Z_i,\hat\gamma_n)$, $LR_n=\sum_{i=1}^n\ell_i$, $\hat\omega_n^2=n^{-1}\sum_i\ell_i^2-(n^{-1}LR_n)^2$ and $\omega_*^2=\operatorname{Var}_G[\log f(Z,\theta_*)-\log h(Z,\gamma_*)]$.

**Theorem (Vuong 1989).** Assume the quasi-MLE regularity conditions for both models and square-integrable envelopes for their log likelihoods in neighborhoods of the pseudo-true values. In the first two bullets assume $\omega_*^2>0$, i.e. the fitted densities are distinguishable under $G$:

- If $E_G[\log f(Z,\theta_*)-\log h(Z,\gamma_*)]=0$, then

    $$
    \frac{LR_n}{\sqrt n\,\hat\omega_n}\xrightarrow{d}N(0,1).
    $$

- If that expectation is positive (negative), the statistic diverges to $+\infty$ ($-\infty$) almost surely.
- If the models are nested with $f(\cdot,\theta_*)=h(\cdot,\gamma_*)$, then $2LR_n$ converges to a weighted sum of independent $\chi^2_1$ variables whose weights are eigenvalues of a matrix built from the Hessian and score-covariance matrices of both models; under correct specification it is $\chi^2$ with degrees of freedom equal to the difference in dimensions.

## Depends on

- [White quasi-maximum likelihood under misspecification](white-quasi-mle-misspecification.md)

## Proof depends on

- [White quasi-maximum likelihood under misspecification](white-quasi-mle-misspecification.md)

## Sources

- Q. H. Vuong (1989). [Likelihood Ratio Tests for Model Selection and Non-Nested Hypotheses](https://doi.org/10.2307/1912557). *Econometrica* 57, 307.
