# Single-regression implied weights

Let the units form a finite type `ι` with `n`
elements, let `S` be the set of treated units, so that the treatment indicator is `Z_i = 1` for
`i ∈ S` and `Z_i = 0` for `i ∈ Sᶜ`, and let `X i ∈ ℝ^κ` be the covariate vectors. Write
`n_t = #S` and `n_c = #Sᶜ`; `X̄_t` and `X̄_c` for the means of the `X i` over `S` and over `Sᶜ`;
`X̄ = n⁻¹ * ∑ᵢ X i` for the full-sample mean; and `S_t = ∑_{i ∈ S} (X i - X̄_t) * (X i - X̄_t)ᵀ`
and `S_c = ∑_{i ∈ Sᶜ} (X i - X̄_c) * (X i - X̄_c)ᵀ` for the scaled within-group covariance
matrices. The single-regression (uniregression imputation, URI) implied weight of unit `i` is
* `w_i = 1 / n_t + (n / n_c) * (X i - X̄_t)ᵀ * (S_t + S_c)⁻¹ * (X̄ - X̄_t)` for `i ∈ S`;
* `w_i = 1 / n_c + (n / n_t) * (X i - X̄_c)ᵀ * (S_t + S_c)⁻¹ * (X̄ - X̄_c)` for `i ∈ Sᶜ`.

Outside the intended domain (nonempty groups, `S_t + S_c` invertible) Lean's conventions apply:
`1 / 0 = 0`, the mean of an empty group is `0`, and a singular matrix has inverse `0`.

## Sources

- A. Chattopadhyay and J. R. Zubizarreta, *On the implied weights of linear regression for causal inference*, Biometrika 110 (2023), 615–629, Section 3, Proposition 1.
