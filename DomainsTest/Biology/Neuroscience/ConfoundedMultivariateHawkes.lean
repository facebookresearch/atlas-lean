/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.ConfoundedMultivariateHawkes
import Mathlib.Tactic.NormNum

/-! # Boundary cases for the recorded and hidden Hawkes model -/

open ConfoundedHawkes Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

-- A spike at zero counts, one at the query time does not, and future spikes do not leak in.
example : history (fun u => (u : ℝ) + 1) {0, 2, 3} 2 = 3 := by
  norm_num [history, Finset.filter_insert, Finset.filter_singleton]

-- Two identical nonzero rates of excitation and inhibition cancel, rather than being rectified.
example : intensity (I := Bool) (fun _ => 3)
    (fun _ j _ => if j then 2 else -2) (fun _ => {0}) true 1 = 3 := by
  norm_num [intensity, history, Fintype.sum_bool]

-- A zero observed history cannot identify the bias coefficient: both 0 and 1 solve the equations.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    ∀ b : Unit → ℝ, IsProjectionBias P (fun _ : Unit => 0) (fun _ : Unit => 0) (fun _ => 1) b := by
  intro b i
  exact covariance_zero_left

-- Empty spike records and zero baseline give a genuine zero process, for any transfer kernel.
example {O H Ω : Type*} [Fintype O] [Fintype H] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ≥0) (K : O ⊕ H → O ⊕ H → ℝ≥0 → ℝ) :
    IsConfoundedHawkes P T (fun _ _ => ∅) 0 K := by
  simp only [IsConfoundedHawkes, stoppedCounts, intensity, history, Finset.filter_empty,
    Finset.sum_empty,
    Finset.sum_const_zero, Pi.zero_apply, add_zero, ite_self, Finset.card_empty, Nat.cast_zero,
    integral_zero, sub_zero]
  refine ⟨inferInstance, Filter.Eventually.of_forall (fun _ _ => Finset.notMem_empty _),
    Filter.Eventually.of_forall (fun _ _ _ _ => disjoint_bot_left),
    fun _ => stronglyMeasurable_const, fun _ => ⟨?_, ?_, ?_⟩⟩
  · exact stronglyMeasurable_const
  · exact Filter.Eventually.of_forall fun _ => ⟨fun _ => le_rfl, integrableOn_zero⟩
  · exact martingale_zero (E := ℝ) _ P

-- Each channel individually has one simple spike, but a shared in-window spike is forbidden.
-- The common time may itself be random, and equality with the horizon is included.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ≥0)
    (τ : Ω → ℝ≥0) (hτ : ∀ w, τ w ≤ T) (μ : Unit ⊕ Unit → ℝ)
    (K : Unit ⊕ Unit → Unit ⊕ Unit → ℝ≥0 → ℝ) :
    ¬ IsConfoundedHawkes P T (fun w _ => {τ w}) μ K := by
  rintro ⟨_, _, hsimple, _⟩
  obtain ⟨w, hw⟩ := hsimple.exists
  have hd := hw (i := Sum.inl ()) (j := Sum.inr ()) (by simp)
  have hm : τ w ∈ ({τ w} : Finset ℝ≥0).filter (· ≤ T) := by simp [hτ]
  exact Finset.disjoint_left.mp hd hm hm

-- A negative rate cannot define a conditional intensity, even when all spike records are empty.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ≥0) :
    ¬ IsConfoundedHawkes (O := Unit) (H := Empty) P T (fun _ _ => ∅) (fun _ => -1) 0 := by
  rintro ⟨_, _, _, _, h⟩
  have ha := ((h (.inl ())).2.1).mono (fun _ hw => hw.1 0)
  norm_num [intensity, history] at ha
  exact IsProbabilityMeasure.ne_zero P ha

-- A completely shared history gives nonzero bias even with zero direct recorded coefficient.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) (hv : covariance X X P ≠ 0) (b : Unit → ℝ) :
    IsProjectionBias P (fun _ : Unit => X) (fun _ : Unit => X) (fun _ => 1) b ↔ b () = 1 := by
  rw [isProjectionBias_iff_normal (fun _ => hX) (fun _ => hX)]
  simp [funext_iff, mulVec, dotProduct, hv]

-- With no hidden feedback, the one indirect path can give a nonzero transfer even if A = 0.
example (u : Matrix Unit Unit ℝ) : effectiveResponse 0 1 u 0 = u := by
  simp [effectiveResponse]

-- With no path from the recorded channels into the hidden ones, all response corrections vanish.
example {O H : Type*} [Fintype H] [DecidableEq H] (A : Matrix O O ℝ) (B : Matrix O H ℝ)
    (D : Matrix H H ℝ) : effectiveResponse A B 0 D = A := by
  simp [effectiveResponse]
