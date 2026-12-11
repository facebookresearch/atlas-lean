# Optimal chemotherapy in a nonlocal transport model of solid tumor growth

**Optimal chemotherapy in a nonlocal transport model of solid tumor growth** (Bouhamidi, El
Harraki and Melouani, Theorems 3.1, 3.2 and 4.2, Lemmas 3.1, 4.2 and 4.3, Theorem 4.1 and
Corollary 4.1). Consider the model `M` (`Model`) on `[0, T] × ℝᴺ`,

`∂ₜp + div(V[w_p] p) = F(p) - C(d, p)`,   `∂ₜd - div(D(x) ∇d) = Γ(I(t), d)`,
  `p(0) = p₀`, `d(0) = d₀`,   `w_p(t, x) = ∫_Ω K(x, y) p(t, y) dy`,

with `T > 0`, `M_tol > 0`, weights `α, β, γ > 0`, under the assumptions (A1)–(A9)
(`Model.Assumptions`, with (A4) and (A7) in the form `Γ(I, 0) = 0`, `F(0) = C(d, 0)` for all `I`,
`d`, with `Γ` and `C` continuous). A state of
an infusion rate `I` is a weak solution `(p, d) ∈ C([0, T]; L¹(ℝᴺ)) × C([0, T]; H¹(ℝᴺ))`
(`Model.IsState`), and `J(I) = ∫₀ᵀ [α ∫ p(t, x) dx + β I(t)²] dt + γ ∫ p(T, x) dx` is evaluated at
the state of `I` (`Model.cost`). Write `‖·‖_∞` for the essential supremum on `ℝᴺ` or on `(0, T)`.

1. **Well-posedness** (Theorem 3.1). For every essentially bounded `I` on `(0, T)`
   (`IsEssBoundedOn`) there is a state `(p, d)`, and two states of `I` agree almost everywhere on
   `ℝᴺ` at every `t ∈ [0, T]`. There are constants `C₁, C₂, C₄ > 0`, the same for every such `I`,
   such that every state of every such `I` satisfies, for `t ∈ [0, T]`,
   `∫ |p(t)| ≤ C₁ (∫ |p₀| + T)`, `‖p(t)‖_∞ ≤ C₂ (‖p₀‖_∞ + T)` and
   `‖d(t)‖_∞ ≤ C₄ (1 + ‖d₀‖_∞ + ‖I‖_∞)`, the essential suprema being finite. If `I ∈ U_ad`
   (`Model.admissibleControls`) and `p₀, d₀ ≥ 0` almost everywhere, then every state has
   `p(t), d(t) ≥ 0` almost everywhere for `t ∈ [0, T]` (Lemma 3.1).
2. **Existence** (Theorem 3.2). Some `I* ∈ U_ad` with a state `(p*, d*)` minimizes `J`:
   `J(I*, p*) ≤ J(I, p)` for every `I ∈ U_ad` and every state `(p, d)` of `I`.
3. **Optimality** (Lemmas 4.2 and 4.3, Theorems 4.1 and 4.2, Corollary 4.1). Assume moreover
   (A10)–(A12) and (A10′), `|∂₁Γ(I, d)| ≤ L |d|` and `|∂₁C(d, p)| ≤ L |p|` for a constant `L`
   (`Model.OptimalityAssumptions`), and let `I ∈ U_ad` with state `(p, d)`.
   * *Gâteaux differentiability.* There are directional derivatives `h ↦ (ξ_h, η_h)`, for
     essentially bounded directions `h`, with `ξ_h(t) ∈ L¹(ℝᴺ)` and
     `η_h(t) ∈ H¹(ℝᴺ) = W^{1,2}(ℝᴺ)` (`MemSobolevWk`) for
     `t ∈ [0, T]`, linear in `h` (almost everywhere on `ℝᴺ` at each `t ∈ [0, T]`) and bounded,
     `∫ |ξ_h(t)| + ‖η_h(t)‖_{H¹} ≤ B ‖h‖_∞`, such that for every choice of states
     `(p_ε, d_ε)` of `I + ε h`, `ε > 0`, the difference quotients converge uniformly in
     `t ∈ [0, T]` as `ε → 0⁺`: `∫ |(p_ε(t) - p(t)) / ε - ξ_h(t)| → 0` and
     `‖(d_ε(t) - d(t)) / ε - η_h(t)‖_{H¹} → 0`, and
     `(J(I + ε h, p_ε) - J(I, p)) / ε → ∫₀ᵀ [α ∫ ξ_h(t, x) dx + 2 β I(t) h(t)] dt +
     γ ∫ ξ_h(T, x) dx` (the source's (45)).
   * *Adjoint state* (Lemma 4.3). The backward adjoint system with `q(T) = γ`, `r(T) = 0`
     (`Model.IsAdjointState`) has a solution `(q, r)`, with `q(t) ∈ L^∞(ℝᴺ)` bounded uniformly
     and weak-* continuous in `t ∈ [0, T]` and `r ∈ C([0, T]; H¹(ℝᴺ))`, unique almost everywhere
     on `ℝᴺ` at every `t ∈ [0, T]`.
   * *Optimal dose* (Corollary 4.1). If `I` is optimal (`J(I, p) ≤ J(I', p')` for every
     `I' ∈ U_ad` and every state `(p', d')` of `I'`), then for every adjoint state `(q, r)` of
     `I`, for almost every `t ∈ [0, T]`,
     `I(t) = max(0, min(M_tol, -(1 / (2 β)) ∫_{ℝᴺ} ∂₁Γ(I(t), d(t, x)) r(t, x) dx))`
     (`doseProjection`).

Integrals are Lebesgue integrals, `0` for a non-integrable integrand; the states, derivatives and
adjoint states above lie in the spaces that make each displayed integral and norm meaningful.
