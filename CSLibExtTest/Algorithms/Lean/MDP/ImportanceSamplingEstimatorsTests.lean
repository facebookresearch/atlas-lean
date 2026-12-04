/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ImportanceSamplingEstimators
import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Importance-sampling estimator tests

One state, actions `Bool`, the fair-coin behavior policy and the target policy that always plays
`true`, so every ratio is `2` at `true` and `0` at `false`. With discount `1/2` and rewards `1, 3`:

* the trajectory with actions `true, true` has cumulative ratios `2, 4`, trajectory-wise estimate
  `4 * (1 + 3/2) = 10` and step-wise estimate `2 * 1 + 1/2 * 4 * 3 = 8`;
* the trajectory with actions `true, false` has cumulative ratios `2, 0`, trajectory-wise estimate
  `0` and step-wise estimate `2`;
* over the dataset of both, `w_1 = w_2 = 2`, the plain estimates average to `5` and the weighted
  ones to `5/2`, the cumulative-ratio-weighted average of the returns;
* the recursion `V⁰ = 0`, `V¹ = 2 * 3 = 6`, `V² = 2 * (1 + 1/2 * 6) = 8` ends at the step-wise
  estimate.

A ratio with zero behavior probability is `0`. For the value: with `0` steps it is `0`, with one
step it is the `μ`- and `π`-average of the mean reward, and a constant mean reward `c` has value
`c * ∑_{t < H} γ ^ t`.
-/

set_option autoImplicit false

namespace CSLibExtTest.Algorithms.Lean.MDP.ImportanceSamplingEstimators

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.OffPolicyEvaluation

private noncomputable def coin : StochasticPolicy Unit Bool :=
  mix (1 / 2) (by norm_num) (by norm_num) (ofDet fun _ => false) (ofDet fun _ => true)

private theorem coin_prob (s : Unit) (a : Bool) : coin.prob s a = 1 / 2 := by
  cases a
  · simp [coin, mix_prob, ofDet_prob]
    norm_num
  · simp [coin, mix_prob, ofDet_prob]

private noncomputable def alwaysTrue : StochasticPolicy Unit Bool := ofDet fun _ => true

private theorem alwaysTrue_prob (s : Unit) (a : Bool) :
    alwaysTrue.prob s a = if a then 1 else 0 := by
  cases a <;> simp [alwaysTrue, ofDet_prob]

private noncomputable def alwaysFalse : StochasticPolicy Unit Bool := ofDet fun _ => false

private theorem alwaysFalse_prob (s : Unit) (a : Bool) :
    alwaysFalse.prob s a = if a then 0 else 1 := by
  cases a <;> simp [alwaysFalse, ofDet_prob]

private def τ₁ : Trajectory Unit Bool 2 := ⟨fun _ => (), ![true, true], ![1, 3]⟩

private def τ₂ : Trajectory Unit Bool 2 := ⟨fun _ => (), ![true, false], ![1, 3]⟩

private def D : Fin 2 → Trajectory Unit Bool 2 := ![τ₁, τ₂]

/-! ### Ratios -/

private theorem ratio_τ₁ (t : Fin 2) : ratio alwaysTrue coin τ₁ t = 2 := by
  fin_cases t <;> simp [ratio, τ₁, alwaysTrue_prob, coin_prob]

private theorem ratio_τ₂_zero : ratio alwaysTrue coin τ₂ 0 = 2 := by
  simp [ratio, τ₂, alwaysTrue_prob, coin_prob]

private theorem ratio_τ₂_one : ratio alwaysTrue coin τ₂ 1 = 0 := by
  simp [ratio, τ₂, alwaysTrue_prob, coin_prob]

/-- With zero behavior probability the ratio is `0` (`x / 0 = 0`). -/
example (t : Fin 2) : ratio alwaysTrue alwaysFalse τ₁ t = 0 := by
  fin_cases t <;> simp [ratio, τ₁, alwaysTrue_prob, alwaysFalse_prob]

private theorem cumRatio_τ₁_one : cumRatio alwaysTrue coin τ₁ 1 = 2 := by
  rw [cumRatio_succ _ _ _ (by norm_num), cumRatio_zero, ratio_τ₁, one_mul]

private theorem cumRatio_τ₁_two : cumRatio alwaysTrue coin τ₁ 2 = 4 := by
  rw [cumRatio_succ _ _ _ (by norm_num), cumRatio_τ₁_one, ratio_τ₁]
  norm_num

private theorem cumRatio_τ₂_one : cumRatio alwaysTrue coin τ₂ 1 = 2 := by
  rw [cumRatio_succ _ _ _ (by norm_num), cumRatio_zero, one_mul]
  exact ratio_τ₂_zero

private theorem cumRatio_τ₂_two : cumRatio alwaysTrue coin τ₂ 2 = 0 := by
  rw [cumRatio_succ _ _ _ (by norm_num), cumRatio_τ₂_one]
  simpa using ratio_τ₂_one

/-! ### Single-trajectory estimates -/

private theorem trajectoryIS_τ₁ : trajectoryIS (1 / 2) alwaysTrue coin τ₁ = 10 := by
  rw [trajectoryIS, cumRatio_τ₁_two]
  simp [discountedReturn, Fin.sum_univ_two, τ₁]
  norm_num

private theorem trajectoryIS_τ₂ : trajectoryIS (1 / 2) alwaysTrue coin τ₂ = 0 := by
  rw [trajectoryIS, cumRatio_τ₂_two, zero_mul]

private theorem stepIS_τ₁ : stepIS (1 / 2) alwaysTrue coin τ₁ = 8 := by
  simp only [stepIS, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two,
    cumRatio_τ₁_one, cumRatio_τ₁_two]
  simp [τ₁]
  norm_num

private theorem stepIS_τ₂ : stepIS (1 / 2) alwaysTrue coin τ₂ = 2 := by
  simp only [stepIS, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two,
    cumRatio_τ₂_one, cumRatio_τ₂_two]
  simp [τ₂]

/-! ### Dataset estimates -/

private theorem D_zero : D 0 = τ₁ := rfl

private theorem D_one : D 1 = τ₂ := rfl

private theorem avgCumRatio_one : avgCumRatio alwaysTrue coin D 1 = 2 := by
  rw [avgCumRatio, Fin.sum_univ_two, D_zero, D_one, cumRatio_τ₁_one, cumRatio_τ₂_one]
  norm_num

private theorem avgCumRatio_two : avgCumRatio alwaysTrue coin D 2 = 2 := by
  rw [avgCumRatio, Fin.sum_univ_two, D_zero, D_one, cumRatio_τ₁_two, cumRatio_τ₂_two]
  norm_num

private theorem trajectoryWIS_zero : trajectoryWIS (1 / 2) alwaysTrue coin D 0 = 5 := by
  rw [trajectoryWIS, avgCumRatio_two, D_zero, cumRatio_τ₁_two]
  simp [discountedReturn, Fin.sum_univ_two, τ₁]
  norm_num

private theorem trajectoryWIS_one : trajectoryWIS (1 / 2) alwaysTrue coin D 1 = 0 := by
  rw [trajectoryWIS, D_one, cumRatio_τ₂_two, zero_div, zero_mul]

private theorem stepWIS_zero : stepWIS (1 / 2) alwaysTrue coin D 0 = 4 := by
  simp only [stepWIS, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two,
    avgCumRatio_one, avgCumRatio_two]
  rw [D_zero, cumRatio_τ₁_one, cumRatio_τ₁_two]
  simp [τ₁]
  norm_num

private theorem stepWIS_one : stepWIS (1 / 2) alwaysTrue coin D 1 = 1 := by
  simp only [stepWIS, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two,
    avgCumRatio_one, avgCumRatio_two]
  rw [D_one, cumRatio_τ₂_one, cumRatio_τ₂_two]
  simp [τ₂]

/-- The weighted trajectory-wise average is the average of the returns weighted by the cumulative
ratios: `(4 * (5/2) + 0 * (5/2)) / (4 + 0) = 5/2`. -/
example : (2 : ℝ)⁻¹ * ∑ i, trajectoryWIS (1 / 2) alwaysTrue coin D i = 5 / 2 := by
  rw [Fin.sum_univ_two, trajectoryWIS_zero, trajectoryWIS_one]
  norm_num

/-! ### The recursion -/

/-- `V⁰ = 0`, `V¹ = ρ₂ (r₂ + γ V⁰) = 6` and `V² = ρ₁ (r₁ + γ V¹) = 8`, the step-wise estimate. -/
example : stepIS (1 / 2) alwaysTrue coin τ₁ = 8 := by
  let V : ℕ → ℝ := fun h => if h = 0 then 0 else if h = 1 then 6 else 8
  have hrec : ∀ t : Fin 2, V (2 - t) = ratio alwaysTrue coin τ₁ t *
      (τ₁.reward t + 1 / 2 * V (2 - ((t : ℕ) + 1))) := by
    intro t
    rw [ratio_τ₁]
    fin_cases t
    · simp [V, τ₁]
      norm_num
    · simp [V, τ₁]
      norm_num
  have h := ((stepIS_recursion (1 / 2) alwaysTrue coin τ₁).2 V (by simp [V]) hrec).1
  rw [← h]
  simp [V]

/-! ### The `H`-step value -/

/-- With no steps the value is `0`. -/
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] (M : MDP S A ℝ) (hM : M.Stochastic)
    (γ : ℝ) (μ : PMF S) (π : StochasticPolicy S A) : hStepValue M hM γ μ π 0 = 0 := by
  simp [hStepValue]

private theorem sum_toReal_pmf {α : Type} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 :=
  (isRowStochastic_ofPMF fun _ : Unit => p).2 ()

/-- A constant mean reward `c` has value `c * ∑_{t < H} γ ^ t`. -/
private theorem hStepValue_const {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A ℝ) (hM : M.Stochastic) (c : ℝ) (hc : ∀ s a, M.reward s a = c) (γ : ℝ)
    (μ : PMF S) (π : StochasticPolicy S A) (H : ℕ) :
    hStepValue M hM γ μ π H = c * ∑ t ∈ Finset.range H, γ ^ t := by
  have hE (s : S) (t : ℕ) : HistoryPolicy.expectedReward M hM π.toHistoryPolicy s t = c := by
    unfold HistoryPolicy.expectedReward
    simp_rw [hc, ← Finset.sum_mul]
    change (∑ h : History S A (t + 1),
      (HistoryPolicy.law M hM π.toHistoryPolicy s (t + 1) h).toReal) * c = c
    rw [sum_toReal_pmf, one_mul]
  simp only [hStepValue, hE]
  rw [← Finset.sum_mul, sum_toReal_pmf, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- With one step, the value is the `μ`- and `π`-average of the mean reward. -/
private theorem hStepValue_one {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A ℝ) (hM : M.Stochastic) (γ : ℝ) (μ : PMF S) (π : StochasticPolicy S A) :
    hStepValue M hM γ μ π 1 = ∑ s, (μ s).toReal * ∑ a, π.prob s a * M.reward s a := by
  simp only [hStepValue, Finset.sum_range_one, pow_zero, one_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have h := HistoryPolicy.sum_law_succ_mul M hM π.toHistoryPolicy s 0
    (fun h a _ => M.reward (History.last 0 h) a)
  unfold HistoryPolicy.expectedReward
  rw [h]
  have hlaw (x : History S A 0) :
      (HistoryPolicy.law M hM π.toHistoryPolicy s 0 x).toReal = if x = s then 1 else 0 := by
    rw [HistoryPolicy.law_toReal_apply]
    by_cases hx : x = s <;>
      simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, hx]
  simp only [hlaw, ite_mul, one_mul, zero_mul]
  change (∑ x : S, if x = s then _ else 0) = _
  rw [Finset.sum_ite_eq' Finset.univ s]
  simp only [Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [StochasticPolicy.toHistoryPolicy_actionLaw_toReal, ← Finset.sum_mul]
  simp [History.last, hM.2 s a]

/-! ### The record -/

private def constMDP : MDP Unit Bool ℝ where
  reward _ _ := 2
  prob _ _ _ := 1

private theorem constMDP_stochastic : constMDP.Stochastic := by
  constructor <;> simp [constMDP]

example : (importanceSamplingEstimates constMDP constMDP_stochastic (1 / 2) (PMF.pure ())
    alwaysTrue coin D) = ⟨3, 5, 5, 5 / 2, 5 / 2⟩ := by
  have hv : hStepValue constMDP constMDP_stochastic (1 / 2) (PMF.pure ()) alwaysTrue 2 = 3 := by
    rw [hStepValue_const constMDP constMDP_stochastic 2 (fun _ _ => rfl)]
    simp [Finset.sum_range_succ]
    norm_num
  simp only [importanceSamplingEstimates, hv, Fin.sum_univ_two, trajectoryWIS_zero,
    trajectoryWIS_one, stepWIS_zero, stepWIS_one]
  rw [D_zero, D_one, trajectoryIS_τ₁, trajectoryIS_τ₂, stepIS_τ₁, stepIS_τ₂]
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.ImportanceSamplingEstimators
