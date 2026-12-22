/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Causality.Robinson
import MathlibExt.Probability.Causality.RLearnerObjective

/-!
# Tests for Robinson residualization and the R-learner objective

A fair-coin experiment has a nonzero treatment contrast and a unique population optimum.
With deterministic treatment the loss is flat. The empirical tests use fold-specific
nuisances and a nonzero penalty, and check which observations each fit sees.
-/

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.Causality
open MathlibExt.Probability.Causality.AugmentedIPW.CrossFitting
  (crossFitEstimator trainData trainFold mem_trainFold)
open scoped ENNReal

namespace MathlibExtTest.Probability.Causality.Robinson

private noncomputable def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coin := by
  constructor
  rw [show (Set.univ : Set Bool) = {true} ∪ {false} by ext b; cases b <;> simp,
    measure_union (by simp) (measurableSet_singleton _)]
  have h (b : Bool) : coin {b} = 2⁻¹ := by cases b <;> simp [coin]
  rw [h, h, ENNReal.inv_two_add_inv_two]

private def treated : Set Bool := {true}

private lemma coinIntegral (f : Bool → ℝ) : ∫ b, f b ∂coin = (f true + f false) / 2 := by
  have h (b : Bool) : coin {b} = 2⁻¹ := by cases b <;> simp [coin]
  rw [integral_fintype (.of_finite)]
  simp [measureReal_def, h]
  ring

private noncomputable def Y : Bool → ℝ := observed treated (fun _ => 1) (fun _ => 3)

-- A misspecified effect incurs positive regret; the true contrast 2 has zero loss.
example : rLoss coin ⊥ treated Y (fun _ => 0) = 1 ∧ rLoss coin ⊥ treated Y (fun _ => 2) = 0 := by
  simp [rLoss, condExp_bot, coinIntegral, Y, observed, treated]
  norm_num

-- The overlap clause applies to a genuinely varying treatment and a nonzero CATE.
example : rLoss coin ⊥ treated Y (fun _ => 2) < rLoss coin ⊥ treated Y (fun _ => 0) := by
  have hInd : CondIndepFun ⊥ bot_le (treated.indicator (1 : Bool → ℝ))
      (fun _ => ((1 : ℝ), (3 : ℝ))) coin := condIndepFun_const_right _ _
  have hY : MemLp Y 2 coin := by
    have h (c : ℝ) : MemLp (fun _ : Bool => c) 2 coin := memLp_const c
    exact ((h 3).indicator (measurableSet_singleton true).nullMeasurableSet).add
      ((h 1).indicator (measurableSet_singleton true).compl.nullMeasurableSet)
  have h := robinson_decomposition_and_r_loss bot_le (measurableSet_singleton true)
    measurable_const measurable_const (integrable_const (1 : ℝ)) (integrable_const (3 : ℝ))
    hInd hY
  have hOv : ∀ᵐ ω ∂coin, (1 / 4 : ℝ) ≤ coin[treated.indicator 1 | ⊥] ω ∧
      coin[treated.indicator 1 | ⊥] ω ≤ 1 - (1 / 4 : ℝ) := by
    apply Filter.Eventually.of_forall
    intro b
    norm_num [condExp_bot, coinIntegral, treated]
  have hτ : coin[(fun _ : Bool => (3 : ℝ)) - (fun _ => 1) | ⊥] = fun _ => 2 := by
    rw [condExp_bot, coinIntegral]
    norm_num
  obtain ⟨_, _, _, _, hcompare, _, hoverlap⟩ := h
  have hmin := isMinOn_iff.mp hcompare (fun _ => 0) ⟨stronglyMeasurable_const, memLp_const 0⟩
  have huniq := ((hoverlap (1 / 4) (by norm_num) hOv).2
    (fun _ => 0) stronglyMeasurable_const (memLp_const 0)).1
  change rLoss coin ⊥ treated Y coin[(fun _ : Bool => (3 : ℝ)) - (fun _ => 1) | ⊥] ≤
    rLoss coin ⊥ treated Y (fun _ => 0) at hmin
  change rLoss coin ⊥ treated Y (fun _ => 0) =
    rLoss coin ⊥ treated Y coin[(fun _ : Bool => (3 : ℝ)) - (fun _ => 1) | ⊥] ↔
      (fun _ => (0 : ℝ)) =ᵐ[coin] coin[(fun _ : Bool => (3 : ℝ)) - (fun _ => 1) | ⊥] at huniq
  rw [hτ] at hmin huniq
  refine lt_of_le_of_ne hmin (fun he => ?_)
  obtain ⟨_, hzero⟩ := (huniq.mp he.symm).exists
  norm_num at hzero

-- No overlap: on the always-treated stratum the R-loss cannot distinguish candidates.
example (τ : Bool → ℝ) : rLoss coin ⊥ Set.univ Y τ = 1 := by
  have hp : coin[(Set.univ : Set Bool).indicator (1 : Bool → ℝ) | ⊥] = 1 := by
    rw [Set.indicator_univ]
    exact condExp_const bot_le 1
  unfold rLoss
  rw [hp]
  norm_num [condExp_bot, coinIntegral, Y, observed, treated]

private def sample (i : ℕ) (_ : Unit) : Unit × ℝ × Bool :=
  if i = 0 then ((), 5, true) else ((), 2, false)

private def fold (_ i : ℕ) : Fin 2 := if i = 0 then 0 else 1

-- The training index for each held-out case is the other case.
example : 1 ∈ trainFold fold 2 0 ∧ 0 ∈ trainFold fold 2 1 ∧
    0 ∉ trainFold fold 2 0 ∧ 1 ∉ trainFold fold 2 1 := by
  simp [fold, mem_trainFold]

-- Leave-out fits give squared residuals 4 and 0, then the objective adds the penalty 3.
example : rLearnerObjective sample fold 2
    (fun k _ _ => if k = 0 then 2 else 3)
    (fun k _ _ => if k = 0 then 1 / 2 else 1 / 2)
    (fun _ => 3) (fun _ => 2) () = 5 := by
  norm_num [rLearnerObjective, crossFitEstimator, sample, fold, Finset.sum_range_succ]

-- The fitted nuisance really can inspect the other unit's outcome, but not its own.
private def other (k : Fin 2) : trainFold fold 2 k :=
  ⟨if k = 0 then 1 else 0, by fin_cases k <;> simp [fold, mem_trainFold]⟩

example : rLearnerObjective sample fold 2
    (fun k data _ => (data (other k)).2.1)
    (fun _ _ _ => 1 / 2) (fun _ => 0) (fun _ => 2) () = 4 := by
  norm_num [rLearnerObjective, crossFitEstimator, sample, fold, other, Finset.sum_range_succ,
    trainData]

-- At `n = 0` the objective is just the penalty. On constants 0 and 1 with penalty `τ ()`,
-- only the constant 0 minimizes. A point with a lower penalty outside the class is excluded.
private def candidates : Set (Unit → ℝ) := {τ | τ () = 0 ∨ τ () = 1}

example : (fun _ : Unit => (0 : ℝ)) ∈
      rLearnerMinimizers sample fold 0 (fun _ _ _ => 0) (fun _ _ _ => 0)
        (fun τ => τ ()) candidates () ∧
    (fun _ : Unit => (1 : ℝ)) ∉
      rLearnerMinimizers sample fold 0 (fun _ _ _ => 0) (fun _ _ _ => 0)
        (fun τ => τ ()) candidates () ∧
    (fun _ : Unit => (-1 : ℝ)) ∉
      rLearnerMinimizers sample fold 0 (fun _ _ _ => 0) (fun _ _ _ => 0)
        (fun τ => τ ()) candidates () := by
  simp only [rLearnerMinimizers, candidates, Set.mem_ofPred_eq, isMinOn_iff, rLearnerObjective,
    crossFitEstimator, Nat.cast_zero, inv_zero, zero_mul, zero_add]
  refine ⟨⟨by norm_num, ?_⟩, ?_, ?_⟩
  · intro τ h
    rcases h with h | h
    · rw [h]
    · rw [h]; norm_num
  · intro h
    have := h.2 (fun _ => 0) (Or.inl rfl)
    norm_num at this
  · intro h
    rcases h.1 with h | h <;> norm_num at h

end MathlibExtTest.Probability.Causality.Robinson
