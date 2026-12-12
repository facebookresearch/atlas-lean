/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Numerical.ValidationConfidenceIntervalAsymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open PhyslibExt.ValidationConfidenceInterval
open MathlibExt.Probability.FiniteProbability
  (sampleMean sampleMean_eq_sum_div sampleVarUnbiased sampleVarUnbiased_eq_sum_div)
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

-- A tied sample has a zero-width interval regardless of the critical value.
example (model x m c : ℝ) :
    model - m ∈ validationInterval model (fun _ : Fin 2 => x) c ↔ m = x := by
  have hmean : sampleMean (fun _ : Fin 2 => x) = x := by
    norm_num [sampleMean_eq_sum_div, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul] <;> ring
  have hvar : sampleVarUnbiased (fun _ : Fin 2 => x) = 0 := by
    simp [sampleVarUnbiased_eq_sum_div, hmean]
  rw [mem_validationInterval_iff, validationErrorEstimate, hmean, hvar, Real.sqrt_zero,
    mul_zero, zero_div]
  constructor
  · intro h
    have h' := abs_le.mp h
    linarith [h'.1, h'.2]
  · rintro rfl
    simp

-- The asymptotic result keeps the varying Student critical value, without assuming normal data.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X P) (hd : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hSq : MemLp (X 0) 2 P) (hv : 0 < variance (X 0) P) :
    Tendsto (fun n : ℕ => P.real {ω | 0 - (∫ z, X 0 z ∂P) ∈
      validationInterval 0 (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - (1 / 2 : ℝ) / 2))}) atTop
        (𝓝 (1 - (1 / 2 : ℝ))) :=
  validationInterval_coverage_tendsto 0 X hi hd hSq hv (α := 1 / 2) (by norm_num [Set.mem_Ioo])
