# Weak state of the tumour–drug system

`(p, d)` is a weak solution on `[0, T]` of

`∂ₜp + div(V[w_p] p) = F(p) - C(d, p)`,   `∂ₜd - div(D(x) ∇d) = Γ(I(t), d)`,

with `p(0) = p₀`, `d(0) = d₀`, in `C([0, T]; L¹(ℝᴺ)) × C([0, T]; H¹(ℝᴺ))`:

* `p(t) ∈ L¹(ℝᴺ)` for `t ∈ [0, T]`, continuous in `L¹`: `∫ |p(s) - p(t)| → 0` as `s → t` in
  `[0, T]`;
* `d(t) ∈ H¹(ℝᴺ) = W^{1,2}(ℝᴺ)` (`MemSobolevWk 1 2`) for `t ∈ [0, T]`, continuous in `H¹`:
  `‖d(s) - d(t)‖_{H¹} → 0`;
* `p(0) = p₀` and `d(0) = d₀` almost everywhere;
* for every space–time test function `φ` on `(0, T) × ℝᴺ` (`IsCylinderTestFunction`),
  `∫₀ᵀ ∫ [p ∂ₜφ + p V[w_p] · ∇ₓφ + (F(p) - C(d, p)) φ] dx dt = 0` and
  `∫₀ᵀ ∫ [d ∂ₜφ - D ∇d · ∇ₓφ + Γ(I(t), d) φ] dx dt = 0`, with `∇d` the weak gradient.
