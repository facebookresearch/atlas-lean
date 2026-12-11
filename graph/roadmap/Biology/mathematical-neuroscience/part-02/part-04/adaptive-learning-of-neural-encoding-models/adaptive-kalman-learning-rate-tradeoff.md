# Adaptive Kalman learning Rate tradeoff

Learning-rate trade-off for adaptive estimation of a fixed linear neural encoding parameter.
The scalar model is `y_t = ψᵀ v_t + z_t`, with independent Gaussian noise of variance `Z > 0`.
For periodic regressors, the analysis replaces their time-varying information matrices by the
period average `H`. Here that approximation is specified as the equivalent observation model
`y_t = B ψ + z_t`, where `B = diagonal (sqrt ∘ h) * Uᵀ`, `Bᵀ B = H`, and `z_t` are independent
standard Gaussian vectors. The estimator uses identity dynamics and process covariance `s I`.
Its posterior covariance is initialized at the stationary solution; the initial mean is arbitrary.
Thus the exact expectations below concern this averaged stationary estimator. They do not assert
exact constant-coefficient dynamics for the original periodic filter.

The actual error covariance tends to `U diag(1 / sqrt(h_i² + 4 h_i / s)) Uᵀ`, whose eigenvalues
strictly increase with the positive learning rate. Mean errors contract with factors
`κ_i / (κ_i + s) = 1 - (sqrt(h_i² s² + 4 h_i s) - h_i s) / 2`, strictly decreasing in `s`.
Here `U` is orthogonal, every `hᵢ > 0`, and `h` is increasing, so `h₀` is the smallest
information eigenvalue; it gives the largest factor, and its factor is the Euclidean norm of the
mean-error map.
For `V > 0` and `V⁻² > h₀²`, the largest rate satisfying the error-covariance spectral-norm bound
is `4 h₀ / (V⁻² - h₀²)`. For `0 < E < 1`, `C > 0` and `Δ > 0`, the smallest rate with
`meanFactor h₀ s ^ (C / Δ) ≤ E` is `(1 - q)² / (h₀ q)`, where `q = E ^ (Δ / C)`.
Real powers express the analysis's interpolated sampling horizon; at integer `C / Δ` this is
also an upper bound on the relative mean error. Dimension and period are positive.

## Sources

- H. Hsieh and M. M. Shanechi, "Optimizing the learning rate for adaptive estimation of neural encoding models", PLoS Computational Biology 14 (2018), e1006168, Methods, equations (1)–(10), Theorems 1–2, https://doi.org/10.1371/journal.pcbi.1006168. The source states Theorems 1–2 for the original periodic filter within the approximation of its analysis; it does not prove these exact statements about the averaged stationary model.
