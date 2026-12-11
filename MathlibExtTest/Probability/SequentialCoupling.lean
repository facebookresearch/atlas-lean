/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.SequentialCoupling
import Mathlib.Probability.Distributions.Bernoulli

/-! # Tests of support-sensitive sequential coupling -/

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.TotalVariationCoupling
open MathlibExt.Probability.TotalVariationDistance (totalVariationDist totalVariationDist_nonneg)
open scoped ENNReal NNReal

private noncomputable def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
private noncomputable abbrev coin := (bernoulliMeasure true false quarter).toPMF
private noncomputable abbrev zeroCoin := PMF.pure false
local notation "δ" => (unitInterval.toNNReal quarter : ℝ≥0∞)

private lemma erase_heads : CoupledWithin coin zeroCoin δ := by
  let pair (b : Bool) := (b, false)
  refine coupledWithin_iff.mpr ⟨coin.map pair, ?_, ?_, ?_⟩
  · exact (PMF.map_comp _ _ _).trans (PMF.map_id _)
  · exact (PMF.map_comp _ _ _).trans (PMF.map_const _ _)
  · have hd : pair ⁻¹' {z | z.1 ≠ z.2} = {true} := by
      ext b; change b ≠ false ↔ b = true; cases b <;> decide
    rw [PMF.toOuterMeasure_map_apply, hd, PMF.toOuterMeasure_apply_singleton, Measure.toPMF_apply,
      bernoulliMeasure_apply_of_mem_of_notMem quarter (measurableSet_singleton true) rfl (by simp)]

-- The second input is always false. The true rows may disagree completely, even though
-- the second-stage error budget is zero.
example : CoupledWithin (coin.bind (fun b ↦ PMF.pure (if b then 7 else 3 : ℕ)))
    (zeroCoin.bind (fun _ ↦ PMF.pure 3)) δ := by
  rw [← add_zero δ]
  apply (sequential_coupling_and_contraction.{0,0,0} coin zeroCoin).1 _ _ erase_heads
  intro b hb
  have he := (PMF.mem_support_pure_iff false b).mp hb
  simp [he, coupledWithin_zero_iff]

-- Two independent quarter-coins, combined by OR, can be coupled to false with budget 1/2.
example : CoupledWithin (coin.bind fun b ↦ coin.map (b || ·)) zeroCoin (ENNReal.ofReal (1 / 2)) := by
  have h := (sequential_coupling_and_contraction coin zeroCoin).2.1 coin zeroCoin Bool.or
    erase_heads erase_heads
  simp only [zeroCoin, PMF.pure_bind, PMF.pure_map, Bool.false_or] at h
  have he : δ + δ = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.coe_add, ENNReal.coe_nnreal_eq]
    congr 1
    norm_num [quarter]
  rwa [he] at h

-- A uniform bound on row distances gives the same numerical factor for arbitrary inputs.
example (p q : PMF (Fin 3)) (K : Fin 3 → PMF Bool) (hK : ∀ a b,
    totalVariationDist (K a).toMeasure (K b).toMeasure ≤ 1 / 2) :
    totalVariationDist (p.bind K).toMeasure (q.bind K).toMeasure ≤
      (1 / 2) * totalVariationDist p.toMeasure q.toMeasure := by
  have h := (sequential_coupling_and_contraction.{0,0,0} p q).2.2 K
  exact h.trans (mul_le_mul_of_nonneg_right (ciSup_le fun a ↦ ciSup_le (hK a))
    totalVariationDist_nonneg)
