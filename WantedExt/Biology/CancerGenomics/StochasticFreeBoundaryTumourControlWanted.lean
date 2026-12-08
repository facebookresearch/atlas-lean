/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumour

/-!
# Unique optimal drug and nutrient control for a stochastic free-boundary tumour model

The well-posedness and optimal-control theorem of Esmaili, Eslahchi and Torres for the radially
symmetric tumour spheroid with multiplicative noise of
`Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumour`: along every continuous sample path
of the driving Brownian motions the controlled state system and the backward adjoint system are
uniquely solvable and Lipschitz in the controls, and on a short enough horizon there is exactly
one optimal control, given by the projection formulas.

The stochastic equations are solved pathwise, as in the source: a field with multiplicative noise
`Y ∑ᵢ kᵢ dBᵢ` is `Y = e^{∑ᵢ kᵢ Bᵢ} 𝔜`, and Itô's product rule turns its equation into a random
partial differential equation for `𝔜` along the path. The statements are made for every
continuous path `B` with `B(0) = 0`, hence for almost every sample path of a Brownian motion.

## References

* S. Esmaili, M. R. Eslahchi and D. F. M. Torres, "Optimal control for a nonlinear stochastic PDE
  model of cancer growth", *Optimization* 73 (2024), no. 9, 2745–2789,
  <https://doi.org/10.1080/02331934.2023.2232141>; preprint arXiv:2307.09574, whose section,
  theorem and equation numbers are used here: Theorem 3.1, Theorems 4.1–4.5.
-/

open Set

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.StochasticFreeBoundaryTumourControlWanted

open Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumour

/-- **Unique optimal drug and nutrient control for a stochastic free-boundary tumour model**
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

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Theorem 3.1 and Theorems 4.1–4.5. -/
theorem_wanted unique_optimal_drug_nutrient_control {m : ℕ} (M : TumourModel m) (I : InitialData)
    (W : CostData) (Bd : ControlBounds) {α p : ℝ} (hyp : Hypotheses M I W Bd α p)
    (B : ℝ → Fin (m + 1) → ℝ) (hB : Continuous B) (hB₀ : B 0 = 0) :
    (∀ T > 0, ∀ u : Control, u.Admissible T p Bd →
      ∃ S, M.IsPathwiseState I B p T u S ∧
        ∀ S', M.IsPathwiseState I B p T u S' → S'.EqOnDomain T S) ∧
    (∀ T > 0, ∃ L > 0, ∀ (u u' : Control) (S S' : State), u.Admissible T p Bd →
      u'.Admissible T p Bd → M.IsPathwiseState I B p T u S → M.IsPathwiseState I B p T u' S' →
      ∀ τ ∈ Icc 0 T, ∀ δ₁ δ₂ δ₃ δ₄ : ℝ, u.DiffBounded τ u' δ₁ δ₂ δ₃ δ₄ →
        S.DiffSumLE τ S' (L * (δ₁ + δ₂ + δ₃ + δ₄))) ∧
    (∀ T > 0, ∀ (u : Control) (S : State), u.Admissible T p Bd → M.IsPathwiseState I B p T u S →
      ∃ Z, M.IsPathwiseAdjoint W B p T S Z ∧
        ∀ Z', M.IsPathwiseAdjoint W B p T S Z' → Z'.EqOnDomain T Z) ∧
    (∀ T > 0, ∀ k > (5 : ℝ), ∃ L > 0, ∀ (u u' : Control) (S S' : State) (Z Z' : Adjoint),
      u.Admissible T p Bd → u'.Admissible T p Bd → M.IsPathwiseState I B p T u S →
      M.IsPathwiseState I B p T u' S' → M.IsPathwiseAdjoint W B p T S Z →
      M.IsPathwiseAdjoint W B p T S' Z' → ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 T) →
      u.DiffProfile T u' g → ∀ τ ∈ Icc 0 T,
        Z.DiffPowLE τ k Z' (L * ∫ ξ in τ..T, ∫ s in (0 : ℝ)..ξ, g s ^ k)) ∧
    ∃ T > 0, ∃ u : Control, M.IsOptimalControl I W Bd B p T u ∧
      (∃ S Z, M.IsPathwiseState I B p T u S ∧ M.IsPathwiseAdjoint W B p T S Z ∧
        M.SatisfiesProjection W Bd T u Z) ∧
      ∀ u', M.IsOptimalControl I W Bd B p T u' → u'.EqOnDomain T u

end WantedExt.Biology.CancerGenomics.StochasticFreeBoundaryTumourControlWanted
