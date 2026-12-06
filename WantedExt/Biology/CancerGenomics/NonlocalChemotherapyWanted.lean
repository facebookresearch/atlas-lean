/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.NonlocalChemotherapy
public import MathlibExt.Analysis.SobolevMorrey

/-!
# Optimal chemotherapy in a nonlocal transport model of solid tumour growth

Bouhamidi, El Harraki and Melouani's results on the nonlocal tumour–chemotherapy model of
`Domains.Biology.CancerGenomics.NonlocalChemotherapy`: the state system is well posed, an optimal
infusion rate exists, and an optimal infusion rate is the clipped dose given by the adjoint state.

## References

* A. Bouhamidi, I. El Harraki, Y. Melouani, *Optimal Control of Medical Drug in a Nonlocal Model of
  Solid Tumor Growth*, arXiv:2503.09208 (2025), <https://doi.org/10.48550/arXiv.2503.09208>:
  Theorem 3.1, Lemma 3.1, Theorem 3.2, Lemmas 4.1–4.3, Theorems 4.1–4.2 and Corollary 4.1, with
  the adjoint system (48). Published as Y. Melouani, A. Bouhamidi, I. El Harraki, *Optimal control
  of medical drug in a nonlocal model of solid tumor growth*, J. Math. Anal. Appl. 560 (2026),
  130573, <https://doi.org/10.1016/j.jmaa.2026.130573>; locators refer to the arXiv version.
-/

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.NonlocalChemotherapy
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (MemSobolevWk)

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.NonlocalChemotherapyWanted

/-- **Optimal chemotherapy in a nonlocal transport model of solid tumor growth** (Bouhamidi, El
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
adjoint states above lie in the spaces that make each displayed integral and norm meaningful. -/
public theorem_wanted wellPosedness_existence_and_optimalDose {N : ℕ} (M : Model N)
    (hT : 0 < M.T) (hM : 0 < M.Mtol) (hα : 0 < M.α) (hβ : 0 < M.β) (hγ : 0 < M.γ)
    (hA : M.Assumptions) :
    -- 1. well-posedness
    ((∀ I : ℝ → ℝ, IsEssBoundedOn M.T I → ∃ p d, M.IsState I p d) ∧
      (∀ (I : ℝ → ℝ) (p₁ d₁ p₂ d₂ : ℝ → Space N → ℝ), IsEssBoundedOn M.T I →
        M.IsState I p₁ d₁ → M.IsState I p₂ d₂ →
        ∀ t ∈ Icc 0 M.T, p₁ t =ᵐ[volume] p₂ t ∧ d₁ t =ᵐ[volume] d₂ t) ∧
      (∃ C₁ C₂ C₄ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₄ ∧
        ∀ (I : ℝ → ℝ) (p d : ℝ → Space N → ℝ), IsEssBoundedOn M.T I → M.IsState I p d →
          ∀ t ∈ Icc 0 M.T,
            ∫ x, |p t x| ≤ C₁ * ((∫ x, |M.p₀ x|) + M.T) ∧
            eLpNorm (p t) ⊤ volume ≤
              ENNReal.ofReal (C₂ * ((eLpNorm M.p₀ ⊤ volume).toReal + M.T)) ∧
            eLpNorm (d t) ⊤ volume ≤
              ENNReal.ofReal (C₄ * (1 + (eLpNorm M.d₀ ⊤ volume).toReal +
                (eLpNorm I ⊤ (volume.restrict (Ioc 0 M.T))).toReal))) ∧
      (∀ I ∈ M.admissibleControls, 0 ≤ᵐ[volume] M.p₀ → 0 ≤ᵐ[volume] M.d₀ →
        ∀ p d : ℝ → Space N → ℝ, M.IsState I p d →
          ∀ t ∈ Icc 0 M.T, 0 ≤ᵐ[volume] p t ∧ 0 ≤ᵐ[volume] d t)) ∧
    -- 2. existence of an optimal infusion rate
    (∃ I ∈ M.admissibleControls, ∃ p d : ℝ → Space N → ℝ, M.IsState I p d ∧
      ∀ I' ∈ M.admissibleControls, ∀ p' d' : ℝ → Space N → ℝ, M.IsState I' p' d' →
        M.cost I p ≤ M.cost I' p') ∧
    -- 3. optimality system
    (M.OptimalityAssumptions →
      ∀ I ∈ M.admissibleControls, ∀ p d : ℝ → Space N → ℝ, M.IsState I p d →
        -- Gâteaux differentiability of the control-to-state map and of the cost
        (∃ ξ η : (ℝ → ℝ) → ℝ → Space N → ℝ,
          (∀ h : ℝ → ℝ, IsEssBoundedOn M.T h → ∀ t ∈ Icc 0 M.T,
            Integrable (ξ h t) ∧ MemSobolevWk 1 2 (η h t)) ∧
          (∀ (h₁ h₂ : ℝ → ℝ) (c : ℝ), IsEssBoundedOn M.T h₁ → IsEssBoundedOn M.T h₂ →
            ∀ t ∈ Icc 0 M.T, ξ (h₁ + c • h₂) t =ᵐ[volume] ξ h₁ t + c • ξ h₂ t ∧
              η (h₁ + c • h₂) t =ᵐ[volume] η h₁ t + c • η h₂ t) ∧
          (∃ B : ℝ, ∀ h : ℝ → ℝ, IsEssBoundedOn M.T h → ∀ t ∈ Icc 0 M.T,
            (∫ x, |ξ h t x|) + h1Norm (η h t) ≤
              B * (eLpNorm h ⊤ (volume.restrict (Ioc 0 M.T))).toReal) ∧
          ∀ h : ℝ → ℝ, IsEssBoundedOn M.T h → ∀ P D : ℝ → ℝ → Space N → ℝ,
            (∀ ε : ℝ, 0 < ε → M.IsState (I + ε • h) (P ε) (D ε)) →
            (∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Icc 0 M.T,
              ∫ x, |(P ε t x - p t x) / ε - ξ h t x| ≤ δ ∧
                h1Norm (fun x => (D ε t x - d t x) / ε - η h t x) ≤ δ) ∧
            Tendsto (fun ε => (M.cost (I + ε • h) (P ε) - M.cost I p) / ε) (𝓝[>] 0)
              (𝓝 ((∫ t in (0)..M.T, (M.α * (∫ x, ξ h t x) + 2 * M.β * I t * h t)) +
                M.γ * ∫ x, ξ h M.T x))) ∧
        -- the adjoint state
        ((∃ q r : ℝ → Space N → ℝ, M.IsAdjointState I p d q r) ∧
          ∀ q₁ r₁ q₂ r₂ : ℝ → Space N → ℝ, M.IsAdjointState I p d q₁ r₁ →
            M.IsAdjointState I p d q₂ r₂ →
            ∀ t ∈ Icc 0 M.T, q₁ t =ᵐ[volume] q₂ t ∧ r₁ t =ᵐ[volume] r₂ t) ∧
        -- the optimal dose
        ((∀ I' ∈ M.admissibleControls, ∀ p' d' : ℝ → Space N → ℝ, M.IsState I' p' d' →
            M.cost I p ≤ M.cost I' p') →
          ∀ q r : ℝ → Space N → ℝ, M.IsAdjointState I p d q r →
            ∀ᵐ t ∂volume.restrict (Ioc 0 M.T),
              I t = doseProjection M.Mtol M.β
                (∫ x, deriv (fun a => M.Γ a (d t x)) (I t) * r t x)))

end WantedExt.Biology.CancerGenomics.NonlocalChemotherapyWanted
