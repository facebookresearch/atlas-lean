# Two-regression implied weights

Let the units form a finite type `ι`, let `S` be the set
of treated units (treatment indicator `Z_i = 1` for `i ∈ S` and `Z_i = 0` for `i ∈ Sᶜ`), let
`X i ∈ ℝ^κ` be the covariate vectors, and let `x ∈ ℝ^κ` be a covariate profile. Write `n_t = #S`
and `n_c = #Sᶜ`; `X̄_t` and `X̄_c` for the means of the `X i` over `S` and over `Sᶜ`; and
`S_t = ∑_{i ∈ S} (X i - X̄_t) * (X i - X̄_t)ᵀ` and `S_c = ∑_{i ∈ Sᶜ} (X i - X̄_c) * (X i - X̄_c)ᵀ`
for the scaled within-group covariance matrices. The two-regression (multi-regression
imputation, MRI) implied weight of unit `i` at `x` is
* `w_i(x) = 1 / n_t + (X i - X̄_t)ᵀ * S_t⁻¹ * (x - X̄_t)` for `i ∈ S`;
* `w_i(x) = 1 / n_c + (X i - X̄_c)ᵀ * S_c⁻¹ * (x - X̄_c)` for `i ∈ Sᶜ`.

Outside the intended domain (nonempty groups, `S_t` and `S_c` invertible) Lean's conventions
apply: `1 / 0 = 0`, the mean of an empty group is `0`, and a singular matrix has inverse `0`.

## Sources

- A. Chattopadhyay and J. R. Zubizarreta, *On the implied weights of linear regression for causal inference*, Biometrika 110 (2023), 615–629, Section 3, Proposition 2.
