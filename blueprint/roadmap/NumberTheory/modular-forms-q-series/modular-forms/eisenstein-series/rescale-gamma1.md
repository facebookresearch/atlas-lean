# Rescaling a modular form for `Γ₁`

For `M ≥ 1` and `d * R ∣ M`, the `ℂ`-linear map sending
a modular form `f` of weight `k` for `Γ₁(R)` to the modular form of weight `k` for `Γ₁(M)` whose
underlying function is `f ∣[k] heckeDiagMatrix d`, the slash of `f` by `diag(d, 1)`. On the upper
half-plane this is `τ ↦ d ^ (k - 1) f (d τ)` (`ModularForm.rescaleGamma1_apply`). This is the
analogue for modular forms for `Γ₁` of `CuspForm.rescaleLin`.
