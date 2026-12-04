/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EpidemicPopulationGamePBR.LocalStability

/-!
# Convergence of the SIRS epidemic population game under perturbed best response dynamics

Draft of the top module.
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.EpidemicPopulationGamePBR

open MathlibExt.GameTheory.PerturbedBestResponse

variable {n : ℕ} [NeZero n]

/-- **Feasible designs for the optimal endemic transmission rate.** For parameters `P`, a
perturbation `Q` with choice function `C = choice Q` and a budget `c*`, a triple `(β, r, I)` is
feasible when `σ < β < β⃗ₙ` (with `β⃗ₙ = β⃗ ⊤` the rate of the last strategy), `r ≥ 0`
coordinatewise, `I ∈ [0, 1]`, `r ⬝ᵥ C(r - c̃(I)) ≤ c*`, `β = β⃗ ⬝ᵥ C(r - c̃(I))` and
`I = η (1 - σ / β)`, where `c̃ᵢ(I) = cᵢ(I) - cₙ(I)`, `σ = γ + θ` and `η = ω / (ω + γ)`. The
optimal endemic transmission rate is the least `β` of a feasible triple.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Definition 1,
problem (11). -/
def IsFeasible (P : Parameters n) (Q : (Fin n → ℝ) → ℝ) (cstar β : ℝ) (r : Fin n → ℝ) (I : ℝ) :
    Prop :=
  P.σ < β ∧ β < P.β ⊤ ∧ (∀ i, 0 ≤ r i) ∧ 0 ≤ I ∧ I ≤ 1 ∧
    r ⬝ᵥ choice Q (r - P.ctilde I) ≤ cstar ∧ β = P.β ⬝ᵥ choice Q (r - P.ctilde I) ∧
    I = P.η * (1 - P.σ / β)

-- The global convergence theorem, from the standing hypotheses.
theorem tendsto_of_isSolution {P : Parameters n} {Q : (Fin n → ℝ) → ℝ}
    (hQ : IsAdmissiblePerturbation Q) (hβ : ∀ i, 0 < P.β i) (hγ : 0 < P.γ) (hω : 0 < P.ω)
    (hκ : 0 < P.κ) (hυ : 0 < P.υ) (hlo : ∃ i, P.β i < P.βbar) (hhi : ∃ j, P.βbar < P.β j)
    {I R q : ℝ → ℝ} {x : ℝ → Fin n → ℝ} (hsol : IsSolution P Q I R q x) (hI0 : 0 < I 0)
    (hx0 : ((∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1)) {Bmin : ℝ} (hσB : P.σ < Bmin)
    (hB : ∀ t, 0 ≤ t → Bmin ≤ P.β ⬝ᵥ x t) :
    ∃ qbar : ℝ, (∀ q' : ℝ, P.β ⬝ᵥ choice Q (q' • P.β + P.payoffBase) = P.βbar ↔ q' = qbar) ∧
      Tendsto q atTop (𝓝 qbar) ∧ Tendsto (fun t => P.β ⬝ᵥ x t) atTop (𝓝 P.βbar) ∧
      Tendsto I atTop (𝓝 (P.η * (1 - P.σ / P.βbar))) ∧
      Tendsto R atTop (𝓝 ((1 - P.η) * (1 - P.σ / P.βbar))) ∧
      Tendsto x atTop (𝓝 (choice Q (qbar • P.β + P.payoffBase))) :=
  Standing.tendsto_all ⟨hQ, hβ, hγ, hω, hκ, hυ, hlo, hhi, hσB, hsol, hI0, hx0, hB⟩

-- The budget-optimal corollary, for any feasible triple.
theorem tendsto_of_isFeasible {P : Parameters n} {Q : (Fin n → ℝ) → ℝ}
    (hQ : IsAdmissiblePerturbation Q) (hβ : ∀ i, 0 < P.β i) (hγ : 0 < P.γ) (hω : 0 < P.ω)
    (hκ : 0 < P.κ) (hυ : 0 < P.υ) {cstar βs Is : ℝ} {rs : Fin n → ℝ}
    (hfeas : IsFeasible P Q cstar βs rs Is) (hrbar : P.rbar = rs) (hβbar : P.βbar = βs)
    (hc : ContinuousAt P.c Is) {I R q : ℝ → ℝ} {x : ℝ → Fin n → ℝ}
    (hsol : IsSolution P Q I R q x) (hI0 : 0 < I 0) (hx0 : ((∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1))
    {Bmin : ℝ} (hσB : P.σ < Bmin) (hB : ∀ t, 0 ≤ t → Bmin ≤ P.β ⬝ᵥ x t) :
    Tendsto (fun t => P.β ⬝ᵥ x t) atTop (𝓝 βs) ∧ Tendsto I atTop (𝓝 Is) ∧
      Tendsto (fun t => P.reward (I t) (q t)) atTop (𝓝 rs) ∧
      rs ⬝ᵥ choice Q (rs - P.ctilde Is) ≤ cstar := by
  obtain ⟨hσβ, hβtop, -, -, -, hcost, hβeq, hIeq⟩ := hfeas
  have hIbar : P.Ibar = Is := by rw [Parameters.Ibar, hβbar, hIeq]
  have hbase : P.payoffBase = rs - P.ctilde Is := by
    rw [Parameters.payoffBase, hrbar, hIbar]
  have hhi : ∃ j, P.βbar < P.β j := ⟨⊤, by rw [hβbar]; exact hβtop⟩
  have hlo : ∃ i, P.β i < P.βbar := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hy, -⟩ := choice_spec hQ (rs - P.ctilde Is)
    set y := choice Q (rs - P.ctilde Is)
    have h1 : ∑ i, P.βbar * y i < ∑ i, P.β i * y i := by
      refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hcon i) (hy.1 i).le)
        ⟨⊤, Finset.mem_univ _, mul_lt_mul_of_pos_right (by rw [hβbar]; exact hβtop) (hy.1 ⊤)⟩
    rw [← Finset.mul_sum, hy.2, mul_one] at h1
    have h2 : P.β ⬝ᵥ y = ∑ i, P.β i * y i := rfl
    rw [hβbar] at h1
    linarith
  obtain ⟨qbar, huniq, hq, hB', hI, -, -⟩ :=
    tendsto_of_isSolution hQ hβ hγ hω hκ hυ hlo hhi hsol hI0 hx0 hσB hB
  have hq0 : qbar = 0 := by
    refine ((huniq 0).1 ?_).symm
    rw [zero_smul, zero_add, hbase, hβbar, hβeq]
  rw [hq0] at hq
  have hIs : P.η * (1 - P.σ / P.βbar) = Is := by rw [hβbar, hIeq]
  rw [hIs] at hI
  refine ⟨by rw [← hβbar]; exact hB', hI, ?_, hcost⟩
  -- `r = q β⃗ + r̄ + c̃(I) - c̃(Ī) → r̄ = r*`
  have hct : ContinuousAt (fun J => P.ctilde J) Is := by
    have h1 : ContinuousAt (fun J => P.c J ⊤) Is := (continuous_apply ⊤).continuousAt.comp hc
    exact continuousAt_pi.2 fun i =>
      ((continuous_apply i).continuousAt.comp hc).sub h1
  have h1 : Tendsto (fun t => P.ctilde (I t)) atTop (𝓝 (P.ctilde Is)) := hct.tendsto.comp hI
  have h2 : Tendsto (fun t => q t • P.β) atTop (𝓝 ((0 : ℝ) • P.β)) := hq.smul_const P.β
  rw [zero_smul] at h2
  have h3 := ((h2.add_const P.rbar).add h1).sub_const (P.ctilde P.Ibar)
  rw [zero_add, hIbar, add_sub_cancel_right, hrbar] at h3
  exact h3.congr fun t => by simp only [Parameters.reward, hrbar, hIbar]

-- The logit local rate, in the form of the page: an equilibrium exists, and below a threshold
-- `υ₀` on the weight every solution near it converges to it exponentially.
theorem locallyExpStable_logit {P : Parameters n} {μ : ℝ} (hμ : 0 < μ) (hβ : ∀ i, 0 < P.β i)
    (hγ : 0 < P.γ) (hω : 0 < P.ω) (hκ : 0 < P.κ) (hσβ : P.σ < P.βbar)
    (hlo : ∃ i, P.β i < P.βbar) (hhi : ∃ j, P.βbar < P.β j) :
    ∃ qbar : ℝ, P.β ⬝ᵥ choice (entropyPerturbation μ) (qbar • P.β + P.payoffBase) = P.βbar ∧
      ∃ υ₀ > 0, ∀ υ : ℝ, 0 < υ → υ < υ₀ → ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧
        ∀ I R q : ℝ → ℝ, ∀ x : ℝ → Fin n → ℝ,
          IsSolution { P with υ := υ } (entropyPerturbation μ) I R q x →
          max (max |I 0 - P.Ibar| |R 0 - (1 - P.η) * (1 - P.σ / P.βbar)|)
              (max |q 0 - qbar| ‖x 0 - choice (entropyPerturbation μ) (qbar • P.β + P.payoffBase)‖)
            < δ →
          ∀ t, 0 ≤ t →
            max (max |I t - P.Ibar| |R t - (1 - P.η) * (1 - P.σ / P.βbar)|)
                (max |q t - qbar| ‖x t - choice (entropyPerturbation μ) (qbar • P.β + P.payoffBase)‖)
              ≤ C * Real.exp (-(α * t)) *
                max (max |I 0 - P.Ibar| |R 0 - (1 - P.η) * (1 - P.σ / P.βbar)|)
                  (max |q 0 - qbar|
                    ‖x 0 - choice (entropyPerturbation μ) (qbar • P.β + P.payoffBase)‖) := by
  obtain ⟨-, qbar, hqbar⟩ := exists_qbar_of (P := P) (isAdmissiblePerturbation_entropy hμ) hlo hhi
  obtain ⟨i₀, hi₀⟩ := hlo
  obtain ⟨j₀, hj₀⟩ := hhi
  have hnc : ∃ i j, P.β i ≠ P.β j := ⟨i₀, j₀, by linarith⟩
  have hβbar : 0 < P.βbar := lt_trans (hβ i₀) hi₀
  have hchoice : choice (entropyPerturbation μ) (qbar • P.β + P.payoffBase) =
      Real.softmax (fun i => (qbar * P.β i + P.payoffBase i) / μ) := by
    rw [choice_entropy hμ]
    simp
  refine ⟨qbar, hqbar, √(weightThresholdSq P μ qbar), ?_, fun υ hυ hυ₀ => ?_⟩
  · exact Real.sqrt_pos.2 (weightThresholdSq_pos hγ hω hκ hσβ hβbar (slope_pos hμ hnc))
  set P' : Parameters n := { P with υ := υ } with hP'
  have hthr : weightThresholdSq P' μ qbar = weightThresholdSq P μ qbar := rfl
  have hυ₀' : P'.υ ^ 2 < weightThresholdSq P' μ qbar := by
    rw [hthr]
    have h1 : υ ^ 2 < √(weightThresholdSq P μ qbar) ^ 2 := by gcongr
    rwa [Real.sq_sqrt (weightThresholdSq_pos hγ hω hκ hσβ hβbar (slope_pos hμ hnc)).le] at h1
  have hqbar' : P'.β ⬝ᵥ Real.softmax (fun i => (qbar * P'.β i + P'.payoffBase i) / μ) =
      P'.βbar := by
    show P.β ⬝ᵥ Real.softmax (fun i => (qbar * P.β i + P.payoffBase i) / μ) = P.βbar
    rw [← hchoice]; exact hqbar
  obtain ⟨δ, C, α, hδ, hC, hα, hdec⟩ :=
    locallyExpStable (P := P') hμ hβ hγ hω hκ hσβ hnc hqbar' hυ hυ₀'
  refine ⟨δ, C, α, hδ, hC, hα, fun I R q x hsol hd0 t ht => ?_⟩
  rw [hchoice] at hd0 ⊢
  exact hdec I R q x hsol hd0 t ht

/-- **SIRS epidemic population game with perturbed best responses: convergence and local rate.**
Let `C = choice Q` be the perturbed best response choice function of an admissible perturbation
`Q` (`IsAdmissiblePerturbation`), and consider the closed loop (`IsSolution`) of the normalized
SIRS model `İ = (𝓑 (1 - I - R) - σ) I`, `Ṙ = γ I - ω R`, the perturbed best response dynamics
`ẋ = C(r - c(I)) - x` with `𝓑 = β⃗ ⬝ᵥ x`, and the payoff mechanism
`q̇ = κ ((Î - I) + η (log I - log Î) + υ² (β̄ - 𝓑) + (𝓑 / γ) (R - R̂) (1 - η - R))`,
`r = q β⃗ + r̄ + c̃(I) - c̃(Ī)`, where `σ = γ + θ`, `ω = ψ + θ`, `η = ω / (ω + γ)`,
`Ī = η (1 - σ / β̄)`, `Î = η (1 - σ / 𝓑)`, `R̂ = (1 - η) (1 - σ / 𝓑)` and `c̃ᵢ = cᵢ - cₙ`
(`Parameters`; logarithms are Lean's `Real.log`). Assume `β⃗ᵢ > 0`, `γ > 0`, `ω > 0`, `κ > 0`.

1. **Global convergence.** If moreover `υ > 0`, `β⃗ᵢ < β̄ < β⃗ⱼ` for some strategies `i, j`, and
   a solution has `I(0) > 0`, `x(0)` in the simplex and `𝓑(t) ≥ 𝓑_min` for all `t ≥ 0`, for some
   `𝓑_min > σ`, then the equation `β̄ = β⃗ ⬝ᵥ C(q̄ β⃗ + r̄ - c̃(Ī))` has a unique solution `q̄`,
   and `q(t) → q̄`, `𝓑(t) → β̄`, `I(t) → η (1 - σ / β̄)`, `R(t) → (1 - η) (1 - σ / β̄)` and
   `x(t) → C(q̄ β⃗ + r̄ - c̃(Ī))`, for every `R(0)` and `q(0)`.
2. **Budget-optimal design.** If `(β*, r*, I*)` is feasible for the optimal endemic transmission
   rate problem with budget `c*` (`IsFeasible`; in particular if it attains the optimal rate),
   `r̄ = r*`, `β̄ = β*`, `υ > 0`, the costs `c` are continuous at `I*`, and a solution satisfies
   the conditions of 1 (with `σ < 𝓑_min`), then `𝓑(t) → β*`, `I(t) → I*` and the reward
   `r(t) → r*`, and `r* ⬝ᵥ C(r* - c̃(I*)) ≤ c*`.
3. **Local rate for the logit rule.** For the entropy perturbation `Q(z) = μ ∑ zᵢ log zᵢ`,
   `μ > 0` (whose choice is the logit rule), if `σ < β̄` and `β⃗ᵢ < β̄ < β⃗ⱼ` for some `i, j`, there
   is `q̄` with `β̄ = β⃗ ⬝ᵥ C(q̄ β⃗ + r̄ - c̃(Ī))` and `υ₀ > 0` such that for every weight
   `υ ∈ (0, υ₀)` (the other parameters fixed) the equilibrium `(Ī, R̄, q̄, x̄)`,
   `R̄ = (1 - η) (1 - σ / β̄)`, `x̄ = C(q̄ β⃗ + r̄ - c̃(Ī))`, is locally exponentially stable: there
   are `δ, C, α > 0` such that every solution whose distance `d(t)` to the equilibrium (the
   largest of `|I - Ī|`, `|R - R̄|`, `|q - q̄|` and the sup norm of `x - x̄`) has `d(0) < δ`
   satisfies `d(t) ≤ C e^{-α t} d(0)` for all `t ≥ 0`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Theorem 1
(item 1), Corollary 1 (item 2) and Proposition 1 (item 3), proved in Appendices B and C. The
condition `β⃗ᵢ < β̄` for some `i`, which the existence of `q̄` needs, and the explicit form of
local exponential stability are not stated in the cited source. -/
theorem convergence_and_local_rate :
    (∀ (P : Parameters n) (Q : (Fin n → ℝ) → ℝ), IsAdmissiblePerturbation Q →
      (∀ i, 0 < P.β i) → 0 < P.γ → 0 < P.ω → 0 < P.κ → 0 < P.υ →
      (∃ i, P.β i < P.βbar) → (∃ j, P.βbar < P.β j) →
      ∀ (I R q : ℝ → ℝ) (x : ℝ → Fin n → ℝ), IsSolution P Q I R q x → 0 < I 0 →
        ((∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1) → ∀ Bmin : ℝ, P.σ < Bmin →
        (∀ t, 0 ≤ t → Bmin ≤ P.β ⬝ᵥ x t) →
        ∃ qbar : ℝ, (∀ q' : ℝ, P.β ⬝ᵥ choice Q (q' • P.β + P.payoffBase) = P.βbar ↔ q' = qbar) ∧
          Tendsto q atTop (𝓝 qbar) ∧ Tendsto (fun t => P.β ⬝ᵥ x t) atTop (𝓝 P.βbar) ∧
          Tendsto I atTop (𝓝 (P.η * (1 - P.σ / P.βbar))) ∧
          Tendsto R atTop (𝓝 ((1 - P.η) * (1 - P.σ / P.βbar))) ∧
          Tendsto x atTop (𝓝 (choice Q (qbar • P.β + P.payoffBase)))) ∧
    (∀ (P : Parameters n) (Q : (Fin n → ℝ) → ℝ), IsAdmissiblePerturbation Q →
      (∀ i, 0 < P.β i) → 0 < P.γ → 0 < P.ω → 0 < P.κ → 0 < P.υ →
      ∀ (cstar βs Is : ℝ) (rs : Fin n → ℝ), IsFeasible P Q cstar βs rs Is →
        P.rbar = rs → P.βbar = βs → ContinuousAt P.c Is →
      ∀ (I R q : ℝ → ℝ) (x : ℝ → Fin n → ℝ), IsSolution P Q I R q x → 0 < I 0 →
        ((∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1) → ∀ Bmin : ℝ, P.σ < Bmin →
        (∀ t, 0 ≤ t → Bmin ≤ P.β ⬝ᵥ x t) →
        Tendsto (fun t => P.β ⬝ᵥ x t) atTop (𝓝 βs) ∧ Tendsto I atTop (𝓝 Is) ∧
          Tendsto (fun t => P.reward (I t) (q t)) atTop (𝓝 rs) ∧
          rs ⬝ᵥ choice Q (rs - P.ctilde Is) ≤ cstar) ∧
    (∀ (P : Parameters n) (μ : ℝ), 0 < μ → (∀ i, 0 < P.β i) → 0 < P.γ → 0 < P.ω → 0 < P.κ →
      P.σ < P.βbar → (∃ i, P.β i < P.βbar) → (∃ j, P.βbar < P.β j) →
      ∃ qbar : ℝ, P.β ⬝ᵥ choice (entropyPerturbation μ) (qbar • P.β + P.payoffBase) = P.βbar ∧
        ∃ υ₀ > 0, ∀ υ : ℝ, 0 < υ → υ < υ₀ → ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧
          ∀ (I R q : ℝ → ℝ) (x : ℝ → Fin n → ℝ),
            IsSolution { P with υ := υ } (entropyPerturbation μ) I R q x →
            max (max |I 0 - P.Ibar| |R 0 - (1 - P.η) * (1 - P.σ / P.βbar)|)
                (max |q 0 - qbar|
                  ‖x 0 - choice (entropyPerturbation μ) (qbar • P.β + P.payoffBase)‖) < δ →
            ∀ t, 0 ≤ t →
              max (max |I t - P.Ibar| |R t - (1 - P.η) * (1 - P.σ / P.βbar)|)
                  (max |q t - qbar|
                    ‖x t - choice (entropyPerturbation μ) (qbar • P.β + P.payoffBase)‖)
                ≤ C * Real.exp (-(α * t)) *
                  max (max |I 0 - P.Ibar| |R 0 - (1 - P.η) * (1 - P.σ / P.βbar)|)
                    (max |q 0 - qbar|
                      ‖x 0 - choice (entropyPerturbation μ) (qbar • P.β + P.payoffBase)‖)) :=
  ⟨fun _ _ hQ hβ hγ hω hκ hυ hlo hhi _ _ _ _ hsol hI0 hx0 _ hσB hB =>
      tendsto_of_isSolution hQ hβ hγ hω hκ hυ hlo hhi hsol hI0 hx0 hσB hB,
    fun _ _ hQ hβ hγ hω hκ hυ _ _ _ _ hfeas hrbar hβbar hc _ _ _ _ hsol hI0 hx0 _ hσB hB =>
      tendsto_of_isFeasible hQ hβ hγ hω hκ hυ hfeas hrbar hβbar hc hsol hI0 hx0 hσB hB,
    fun _ _ hμ hβ hγ hω hκ hσβ hlo hhi => locallyExpStable_logit hμ hβ hγ hω hκ hσβ hlo hhi⟩

end Domains.Biology.Epidemiology.EpidemicPopulationGamePBR
