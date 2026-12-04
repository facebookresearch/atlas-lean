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

The closed loop of a normalized SIRS epidemic model, a population following the perturbed best
response dynamics of an admissible perturbation and a planner's payoff mechanism
(`Domains.Biology.Epidemiology.EpidemicPopulationGamePBR.Model`), with positive rates `β⃗ᵢ`, `γ`,
`ω` and gains `κ`, `υ`, and a target `β̄` strictly between two strategy rates, converges to the
planner's target from every initial state with `I(0) > 0` and `x(0)` in the simplex whose mean
transmission rate stays above some `𝓑_min > σ`. With the logit rule and `σ < β̄`, its
equilibrium is locally exponentially stable when the constant `υ` is small.

## Main definitions

* `IsFeasible`: the constraints of the optimal endemic transmission rate problem.

## Main results

* `convergence_and_local_rate`: under the conditions above, the global convergence of every
  solution with `I(0) > 0`, `x(0)` in the simplex and `𝓑 ≥ 𝓑_min > σ`, its consequences for a
  feasible (in particular an optimal) design with costs continuous at its `I*`, including the
  limit of the average reward, and the local exponential stability of the equilibrium
  for the logit rule, `σ < β̄` and small `υ`.

## References

* S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best
  response dynamics*, IEEE Transactions on Automatic Control 70 (2025), 6036–6049;
  arXiv:2401.15475 (version 3), Definition 1, Theorem 1, Proposition 1, Corollary 1, Remark 3
  and Appendices B and C.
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
`I = η (1 - σ / β)`, where `c̃ᵢ(I) = cᵢ(I) - cₙ(I)`, `σ = γ + θ`, `ω = ψ + θ` and
`η = ω / (ω + γ)`, with Lean's convention `x / 0 = 0`. The source defines the optimal endemic
transmission rate `β*`, for a budget `c* > 0`, as the least `β` over feasible triples.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Definition 1
(the constraints of the optimization problem (9)). -/
def IsFeasible (P : Parameters n) (Q : (Fin n → ℝ) → ℝ) (cstar β : ℝ) (r : Fin n → ℝ) (I : ℝ) :
    Prop :=
  P.σ < β ∧ β < P.β ⊤ ∧ (∀ i, 0 ≤ r i) ∧ 0 ≤ I ∧ I ≤ 1 ∧
    r ⬝ᵥ choice Q (r - P.ctilde I) ≤ cstar ∧ β = P.β ⬝ᵥ choice Q (r - P.ctilde I) ∧
    I = P.η * (1 - P.σ / β)

-- The corollary for any feasible triple: item 2 of `convergence_and_local_rate`, under its
-- hypotheses.
private theorem tendsto_of_isFeasible {P : Parameters n} {Q : (Fin n → ℝ) → ℝ}
    (hQ : IsAdmissiblePerturbation Q) (hβ : ∀ i, 0 < P.β i) (hγ : 0 < P.γ) (hω : 0 < P.ω)
    (hκ : 0 < P.κ) (hυ : 0 < P.υ) {cstar βs Is : ℝ} {rs : Fin n → ℝ}
    (hfeas : IsFeasible P Q cstar βs rs Is) (hrbar : P.rbar = rs) (hβbar : P.βbar = βs)
    (hc : ContinuousAt P.c Is) {I R q : ℝ → ℝ} {x : ℝ → Fin n → ℝ}
    (hsol : IsSolution P Q I R q x) (hI0 : 0 < I 0) (hx0 : ((∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1))
    {Bmin : ℝ} (hσB : P.σ < Bmin) (hB : ∀ t, 0 ≤ t → Bmin ≤ P.β ⬝ᵥ x t) :
    Tendsto (fun t => P.β ⬝ᵥ x t) atTop (𝓝 βs) ∧ Tendsto I atTop (𝓝 Is) ∧
      Tendsto (fun t => P.reward (I t) (q t)) atTop (𝓝 rs) ∧
      Tendsto (fun t => P.reward (I t) (q t) ⬝ᵥ x t) atTop
        (𝓝 (rs ⬝ᵥ choice Q (rs - P.ctilde Is))) ∧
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
  obtain ⟨qbar, huniq, hq, hB', hI, -, hx⟩ :=
    tendsto_of_isSolution hQ hβ hγ hω hκ hυ hlo hhi hsol hI0 hx0 hσB hB
  have hq0 : qbar = 0 := by
    refine ((huniq 0).1 ?_).symm
    rw [zero_smul, zero_add, hbase, hβbar, hβeq]
  rw [hq0] at hq hx
  rw [zero_smul, zero_add, hbase] at hx
  have hIs : P.η * (1 - P.σ / P.βbar) = Is := by rw [hβbar, hIeq]
  rw [hIs] at hI
  -- `r = q β⃗ + r̄ + c̃(I) - c̃(Ī) → r̄ = r*`
  have hr : Tendsto (fun t => P.reward (I t) (q t)) atTop (𝓝 rs) := by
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
  -- the average reward `r ⬝ᵥ x` tends to `r* ⬝ᵥ C(r* - c̃(I*))`
  have hdot : Continuous fun w : (Fin n → ℝ) × (Fin n → ℝ) => w.1 ⬝ᵥ w.2 :=
    continuous_fst.dotProduct continuous_snd
  exact ⟨by rw [← hβbar]; exact hB', hI, hr,
    (hdot.tendsto (rs, choice Q (rs - P.ctilde Is))).comp (hr.prodMk_nhds hx), hcost⟩

/-- **SIRS epidemic population game with perturbed best responses: convergence and local rate.**
Let `C = choice Q` be the choice function of an admissible perturbation `Q`
(`IsAdmissiblePerturbation`: `C²` near the open simplex `int 𝕏`, strictly convex on it, and with
gradient along the simplex blowing up at its boundary), and consider solutions (`IsSolution`) of
the closed loop `İ = (𝓑 (1 - I - R) - σ) I`, `Ṙ = γ I - ω R`,
`q̇ = κ ((Î - I) + η (log I - log Î) + υ² (β̄ - 𝓑) + (𝓑 / γ) (R - R̂) (1 - η - R))` and
`ẋ = C(r - c(I)) - x`, where `𝓑 = β⃗ ⬝ᵥ x`, `r = q β⃗ + r̄ + c̃(I) - c̃(Ī)`, `c̃ᵢ = cᵢ - cₙ`,
`σ = γ + θ`, `ω = ψ + θ`, `η = ω / (ω + γ)`, `Ī = η (1 - σ / β̄)`, `Î = η (1 - σ / 𝓑)` and
`R̂ = (1 - η) (1 - σ / 𝓑)` (`Parameters`; `log` is `Real.log`). Assume `β⃗ᵢ > 0` for all `i`,
`γ > 0`, `ω > 0` and `κ > 0`.

1. **Global convergence.** If `υ > 0`, `β⃗ᵢ < β̄ < β⃗ⱼ` for some strategies `i` and `j`, and a
   solution has `I(0) > 0`, `x(0)` in the simplex `𝕏` and `𝓑(t) ≥ 𝓑_min` for all `t ≥ 0`, for
   some `𝓑_min > σ`, then `β̄ = β⃗ ⬝ᵥ C(q̄ β⃗ + r̄ - c̃(Ī))` has a unique solution `q̄`, and
   `q(t) → q̄`, `𝓑(t) → β̄`, `I(t) → η (1 - σ / β̄)`, `R(t) → (1 - η) (1 - σ / β̄)` and
   `x(t) → C(q̄ β⃗ + r̄ - c̃(Ī))`.
2. **Feasible and optimal designs.** If `(β*, r*, I*)` is feasible for the optimal endemic
   transmission rate problem with budget `c*` (`IsFeasible`; in particular if it attains the
   optimal rate), `r̄ = r*`, `β̄ = β*`, `υ > 0`, the costs `c` are continuous at `I*`, and a
   solution has `I(0) > 0`, `x(0) ∈ 𝕏` and `𝓑(t) ≥ 𝓑_min > σ` for all `t ≥ 0`, then
   `𝓑(t) → β*`, `I(t) → I*`, the reward `r(t) → r*`, the average reward `r(t) ⬝ᵥ x(t)` tends
   to `r* ⬝ᵥ C(r* - c̃(I*))`, and `r* ⬝ᵥ C(r* - c̃(I*)) ≤ c*`.
3. **Local rate for the logit rule.** Let `Q z = μ ∑ zᵢ log zᵢ` with `μ > 0`, whose choice is the
   logit rule. If `σ < β̄` and `β⃗ᵢ < β̄ < β⃗ⱼ` for some `i` and `j`, there are `q̄` with
   `β̄ = β⃗ ⬝ᵥ C(q̄ β⃗ + r̄ - c̃(Ī))` and `υ₀ > 0` such that, for every `υ ∈ (0, υ₀)` (the other
   parameters fixed), the equilibrium `(Ī, R̄, q̄, x̄)` with `R̄ = (1 - η) (1 - σ / β̄)` and
   `x̄ = C(q̄ β⃗ + r̄ - c̃(Ī))` is locally exponentially stable: there are `δ, K, α > 0` such that
   every solution whose distance `d(t)` to the equilibrium, the largest of `|I(t) - Ī|`,
   `|R(t) - R̄|`, `|q(t) - q̄|` and the sup norm of `x(t) - x̄`, has `d(0) < δ` satisfies
   `d(t) ≤ K e^{-α t} d(0)` for all `t ≥ 0`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Theorem 1
(item 1), Corollary 1 and Remark 3 (2) (item 2, whose limit of the average reward is stated in
Section III-A before Corollary 1), and Proposition 1 (item 3), with proofs in
Appendices B and C. The source takes `β⃗₁ < ⋯ < β⃗ₙ` and `c₁ > ⋯ > cₙ` (Section I-C), `r̄ ≥ 0`
(Section III), `c* > 0` (Definition 1), `σ < 𝓑_min < β̄ < β⃗ₙ` (Theorem 1), and initial states
with `I(0) ∈ (0, 1]` and `R(0) ∈ [0, 1 - I(0)]` (Section I-C). Not stated in the cited source:
the condition `β⃗ᵢ < β̄` for some `i`, without which `q̄` need not exist; the explicit sign
conditions `γ > 0` and `ω > 0`; the reading of steepness with the gradient along the simplex;
dropping the orderings, the continuity of `c` outside item 2, `r̄ ≥ 0`, `c* > 0`, the bound
`𝓑_min < β̄`, `I(0) ≤ 1` and the conditions on `R(0)`; item 2 for every feasible triple; and the
explicit form of local exponential stability in item 3. -/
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
          Tendsto (fun t => P.reward (I t) (q t) ⬝ᵥ x t) atTop
            (𝓝 (rs ⬝ᵥ choice Q (rs - P.ctilde Is))) ∧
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
