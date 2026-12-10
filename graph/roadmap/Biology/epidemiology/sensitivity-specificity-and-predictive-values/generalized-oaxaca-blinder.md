# Model standardization and residual expansion of the generalized Oaxaca–Blinder estimator

**Model standardization and residual expansion of the generalized Oaxaca–Blinder
estimator.** Generalized Oaxaca–Blinder imputation, model standardization under prediction
unbiasedness, and its residual expansion under complete randomization. Fitted prediction
functions may depend on the assignment; reference prediction functions are deterministic.
Constant arm means recover the difference in means. Mean-centered affine fits satisfying
prediction unbiasedness recover the intercept contrast, including Lin's separate-arm OLS
fits with intercepts (the intercept normal equations give the stated calibration).

With nonvanishing allocation, stability, calibration and a vanishing error process, the
scaled estimation error has the centered arm-residual expansion stated below. For
consistency, the residual mean-square condition `MSE_N(μ̇_z) / N → 0` is made explicit,
as in the consistency condition of Guo and Basse, Theorem 2; it is automatic under the
bounded fourth moments in the Gaussian refinement. Limiting means and covariances refer
to `(y(0), y(1), μ̇₀(x), μ̇₁(x))`; covariances use divisor `N`, which has the same limit
as divisor `N - 1`. The limiting variance is
`V₁ / p₁ + V₀ / p₀ - (V₁ + V₀ - 2 C₀₁)` for the reference residuals. A zero variance
allows a degenerate Gaussian; a positive variance gives a law with null singletons.

## Sources

- K. Guo and G. Basse, "The generalized Oaxaca–Blinder estimator", Journal of the American Statistical Association (2023), https://doi.org/10.1080/01621459.2021.1941053; P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder estimators", Biometrika (2024), https://doi.org/10.1093/biomet/asad036, equation (1) and Assumptions 1–5.
