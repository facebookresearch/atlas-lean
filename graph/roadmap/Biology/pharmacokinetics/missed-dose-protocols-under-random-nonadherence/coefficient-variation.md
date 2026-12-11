# Coefficient Variation

For protocol `q` and per-interval survival fraction $\alpha$, the coefficient of variation of
the relative exposure $\operatorname{relativeExposure}(\alpha, q)$ under the adherence law `μ`:
$\sqrt{\operatorname{variance}(\operatorname{relativeExposure}(\alpha, q), \mu)}$ divided by
$\operatorname{meanExposure}(\mu, \alpha, q)$, with Mathlib's `variance` and
$\operatorname{meanExposure}(\mu, \alpha, q)$ equal to
$\int \operatorname{relativeExposure}(\alpha, q, \xi)\, d\mu(\xi)$. It is read as a coefficient of
variation only when that mean is positive.
