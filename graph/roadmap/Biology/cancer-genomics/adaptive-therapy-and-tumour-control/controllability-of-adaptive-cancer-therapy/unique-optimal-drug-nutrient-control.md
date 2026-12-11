# Unique optimal drug and nutrient control for a stochastic free-boundary tumour model

(Esmaili, Eslahchi and Torres, Theorems 3.1 and 4.1–4.5). Let the model `M`, the initial and
boundary data `I`, the cost data `W` and the control bounds `Bd` satisfy Assumption 3.1, the
initial conditions (30) and the hypotheses on the control data, for a Hölder exponent
`0 < α < 1` and an exponent `p > 5` (`Hypotheses`), and let `B = (B₀, …, B_m)` be a continuous
path with `B(0) = 0`, such as almost every sample path of a Brownian motion. Along `B`:

1. **State.** For every horizon `T > 0` and every admissible control
   `(u₁, u₂, c̄, w̄) ∈ 𝒞_ad × 𝒲_ad × 𝒞¹_ad × 𝒲¹_ad`, the controlled stochastic system
   (equations (57)–(67)) has a pathwise solution `(c, w, p, q, a, η)`, unique on
   `[0, 1] × [0, T]` (`TumourModel.IsPathwiseState`). The solution map is Lipschitz: there is
   `λ₀ > 0` such that for admissible controls `u`, `u'` with states `S`, `S'`, every
   `τ ∈ [0, T]` and all `δᵢ` bounding the control differences on `[0, τ]`, the sum of the
   sup-norms of the state differences over `[0, 1] × [0, τ]` is at most `λ₀ (δ₁ + δ₂ + δ₃ + δ₄)`.
2. **Adjoint.** For every `T > 0`, every admissible control and its state, the backward stochastic
   adjoint system (equations (70)–(82)) has a pathwise solution
   `(z_c, z_w, z_p, z_q, z_a, z_η)`, unique on `[0, 1] × [0, T]`
   (`TumourModel.IsPathwiseAdjoint`). For every `k > 5` there is `λ₂ > 0` such that for
   admissible controls `u`, `u'` with states and adjoints `Z`, `Z'` and every function `g`
   continuous on `[0, T]` dominating the sum of the sup-norms over `ρ` of the control differences
   at each time, the `k`-th power of the sum of the sup-norms over `ρ` of the adjoint differences
   at time `τ ∈ [0, T]` is at most `λ₂ ∫_τ^T ∫₀^ξ g(s)^k ds dξ`.
3. **Optimal control.** There is a horizon `T > 0` with a control `u* = (u₁*, u₂*, c̄*, w̄*)` that
   is optimal (`TumourModel.IsOptimalControl`: admissible, with
   `J(u*) ≤ J(u)` for every admissible `u`, where `J` is the cost functional), unique among
   optimal controls on `[0, 1] × [0, T]` and `[0, T]`, and satisfying the projection formulas
   `u₁* = 𝓕₁(-z_c + r₁*)`, `u₂* = 𝓕₂(-z_w + r₂*)`, `c̄* = 𝓕₃(D₁ ∂_ρ z_c(1, ·) + r₃*)`,
   `w̄* = 𝓕₄(D₂ ∂_ρ z_w(1, ·) + r₄*)` with its state and adjoint, where `𝓕ᵢ` clips to
   `[lᵢ*, lᵢ**]`.

## Sources

- S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Theorem 3.1 and Theorems 4.1–4.5.
