# A test from two estimators

**A test from two estimators** (Ramos-Onsins et al. 2023, Eq. (7)): for a sequence length
`L > 0` and weights `w`, `w'`, the test with weights `W_i = w_i - w'_i` is the standardized
difference `(θ̂_w - θ̂_w') / √Var_μ(θ̂_w - θ̂_w')` of the estimators
`θ̂_w = L⁻¹ ∑_{i=1}^{n-1} i w_i ξ_i` and `θ̂_w'`. When `∑_i w_i = ∑_i w'_i = 1` these are unbiased
estimators of `θ` under the neutral means `E ξ_i = θ L / i` (`VariableSFS.integral_thetaWeighted`
applied to the rate `θ L` of the whole sequence gives `E[L θ̂_w] = θ L`), and the weights
`w_i - w'_i` sum to `0`.
