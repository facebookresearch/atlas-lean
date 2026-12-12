# Weak adjoint state

For the control `I` and its state `(p, d)`, `(q, r)` is a weak
solution on `[0, T]` of the backward adjoint system

`-∂ₜq - V[w_p] · ∇q - ∫_Ω K(y, x) (p V'[w_p] · ∇q)(t, y) dy - g(d, p) q = α`,
  `-∂ₜr - div(D(x) ∇r) - ∂₂Γ(I, d) r = -∂₁C(d, p) q`,   `q(T) = γ`, `r(T) = 0`,

with `g(d, p) = F'(p) - ∂₂C(d, p)`:

* `q(t) ∈ L^∞(ℝᴺ)` for `t ∈ [0, T]`, with `‖q(t)‖_∞ ≤ B` for a constant `B`, and weak-* continuous:
  `∫ q(s) ψ → ∫ q(t) ψ` as `s → t` in `[0, T]`, for every integrable `ψ`;
* `r(t) ∈ H¹(ℝᴺ)` for `t ∈ [0, T]`, continuous in `H¹`;
* `q(T) = γ` and `r(T) = 0` almost everywhere;
* for every space–time test function `φ` on `(0, T) × ℝᴺ`, writing `V = V[w_p]`,
  `∫₀ᵀ ∫ [q ∂ₜφ + q div(V φ) + 𝒩q φ - g(d, p) q φ - α φ] dx dt = 0` and
  `∫₀ᵀ ∫ [r ∂ₜφ + D ∇r · ∇ₓφ - ∂₂Γ(I, d) r φ + ∂₁C(d, p) q φ] dx dt = 0`, where
  `𝒩q = Model.adjointNonlocalTerm` is the nonlocal term moved onto `q` by integration by parts
  (the source's (51)), and `q div(V φ)` comes from `-V · ∇q` in the same way.

Here `∂₁`, `∂₂` are derivatives in the first and second argument.
