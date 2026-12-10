# Logit-linear mixed model

The joint law of the random effect `g` and the allele counts
`Y` of Eq. (1), for cluster sizes `n`, dates `t`, covariance structure `K`, intercept `α`,
selection coefficient `s` and drift variance `σ²`: `N(0, σ² K) ⊗ countKernel n α s t` on
random effects and count vectors, so that `g ~ N(0, σ² K)` and, given `g`, the counts are
independent with `Y_m ~ Bin(2 n_m, p_m)` and `ln (p_m / (1 - p_m)) = α + s t_m + g_m`.
Directional selection is the alternative `s ≠ 0`.

## Sources

- A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional selection across West Eurasia", Nature 654 (2026), Methods, "Testing for selection while correcting for population structure", Eq. (1), and "Fitting the generalized linear mixed model (GLMM)".
