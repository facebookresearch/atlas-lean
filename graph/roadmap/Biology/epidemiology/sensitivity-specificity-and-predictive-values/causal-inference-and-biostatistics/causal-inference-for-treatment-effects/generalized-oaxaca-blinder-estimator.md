# Generalized Oaxaca-Blinder imputation estimator in a completely randomized experiment

**Definition (eq. 1).** Let a finite population of $N$ units have potential outcomes $y_i(0), y_i(1)$ and covariates $x_i \in \mathbb{R}^k$, let $\hat\mu_0, \hat\mu_1 : \mathbb{R}^k \to \mathbb{R}$ be prediction functions for the control and treated outcomes, and let $S$ be the treated set, with arm $1$ the set $S$ and arm $0$ its complement. Impute

$$\hat y_i(z) = \begin{cases} y_i(z) & i \text{ in arm } z,\\ \hat\mu_z(x_i) & \text{otherwise},\end{cases} \qquad \hat\tau_{\mathrm{gOB}} = N^{-1}\sum_{i=1}^N\{\hat y_i(1) - \hat y_i(0)\}.$$

For $N = 0$ the average is $0$ by the division convention.

## Sources

- P. L. Cohen and C. B. Fogarty, *No-harm calibration for generalized Oaxaca-Blinder estimators*, Biometrika (2024). <https://doi.org/10.1093/biomet/asad036>
- K. Guo and G. Basse, *The generalized Oaxaca-Blinder estimator*, J. Amer. Statist. Assoc. (2023). <https://doi.org/10.1080/01621459.2021.1941053>
