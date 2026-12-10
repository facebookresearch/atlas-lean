# Optimal instruments estimated by Lasso

When the optimal instrument $E[d_i \mid x_i]$ is approximately a sparse linear combination of a very large set of technical instruments, possibly many more than observations, estimating it by Lasso or post-Lasso with data-driven penalty loadings and using the fit as the instrument gives an IV estimator that is root-$n$ consistent and asymptotically normal, and efficient under homoscedasticity, provided $s^2\log^2(p \vee n)/n \to 0$.

## Idea

The conditional mean of the regressors is the variance-minimizing instrument, but it must be estimated. Approximate sparsity means that a few unknown terms capture it, and Lasso finds them at near-oracle rates even with non-Gaussian, heteroscedastic first-stage errors, because self-normalized penalty loadings control the largest coordinate of the score. Estimation error in the instrument then affects the IV estimator only through a term that vanishes faster than $n^{-1/2}$.

## Statements

- [Inference with optimal instruments estimated by Lasso or post-Lasso](inference-with-lasso-estimated-optimal-instruments.md)
- [Sparse models for optimal instruments and Lasso estimation](sparse-optimal-instruments-and-lasso.md): the model, the estimators and the eigenvalue conditions
- [The conditional mean of the regressors is the optimal instrument](optimal-instrument-minimizes-the-iv-asymptotic-variance.md)
- [Sublinearity of maximal sparse eigenvalues](sublinearity-of-maximal-sparse-eigenvalues.md)
- [Rates for Lasso and post-Lasso with non-Gaussian, heteroscedastic errors](lasso-and-post-lasso-rates-under-heteroscedasticity.md)

## Sources

- A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, "Sparse models and methods for optimal instruments with an application to eminent domain", *Econometrica* 80(6):2369–2429, 2012, <https://doi.org/10.3982/ECTA9626>, Sections 2–4 and the Appendix.
