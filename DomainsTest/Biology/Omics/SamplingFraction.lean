/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.SamplingFraction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Checks on sampling-fraction correction and available-case normalization -/

open Domains.Biology.Omics.SamplingFraction Finset

set_option linter.privateModule false

-- Precisions 1 and 1/3 give weights 3/4 and 1/4. Even after removing a row
-- offset of 8 the first estimated residual is 1, not its oracle value 4.
example : estimatedResidual ({false, true} : Finset Bool) (fun j ↦ if j then 3 else 1)
    (fun j ↦ 8 + if j then 0 else 4) false = 1 := by
  norm_num [estimatedResidual, precisionWeight]

-- Only the sample offset varies: samples 1, 2 and 3 have offsets -4, -2 and 0. At sample 1
-- both features are present. Their different centering panels have means -3 and -2, so even
-- with equal weights the row correction cannot remove both centered offsets.
example :
    let offset : ℕ → ℝ := fun i ↦ if i = 1 then -4 else if i = 2 then -2 else 0
    let panel : Bool → Finset ℕ := fun j ↦ if j then {1, 3} else {1, 2}
    let row : Bool → ℝ := fun j ↦ centered (panel j) offset 1
    let residual := estimatedResidual ({false, true} : Finset Bool) (fun _ ↦ 1) row
    row false = -1 ∧ row true = -2 ∧ residual false = 1 / 2 ∧ residual true = -1 / 2 := by
  norm_num [centered, expect_eq_sum_div_card, estimatedResidual, precisionWeight]

-- Samples 0 and 1 are shared. Sample 2 changes only the first marginal mean;
-- sample 3 changes only the second. Pairwise centering would give covariance +1.
private def samples (j : Bool) : Finset ℕ := if j then {0, 1, 3} else {0, 1, 2}

private def values (i : ℕ) (j : Bool) : ℝ :=
  if i = 1 then 2 else if i = 2 ∧ j = false then 10 else if i = 3 ∧ j = true then -2 else 0

example : availableCovariance samples values false true = -2 := by
  norm_num [availableCovariance, centered, samples, values, expect_eq_sum_div_card,
    Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem]

example : availableCovariance samples values false false = 56 / 3 ∧
    availableCovariance samples values true true = 8 / 3 := by
  norm_num [availableCovariance, centered, samples, values, expect_eq_sum_div_card]

-- In a constant column there is no statistical correlation, not a unit diagonal.
example : availableCorrelation (fun _ : Unit ↦ ({0, 1} : Finset ℕ)) (fun _ _ ↦ 4) () () = 0 := by
  norm_num [availableCorrelation, availableCovariance, centered, expect_eq_sum_div_card]

-- The marginal ties at 2 occupy ranks 2 and 3.
example : midrank ({0, 1, 2} : Finset ℕ) (fun i ↦ if i = 0 then 0 else 2) 1 = 5 / 2 := by
  norm_num [midrank, Finset.filter_insert, Finset.filter_singleton]

-- Unit latent variances and common noise variance 3 turn correlation -1 into -1/4.
-- This applies the population theorem, not an assumption about corrected correlations.
example {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {A E : Fin 2 → Bool → Ω → ℝ} {σ : Bool → Bool → ℝ}
    (h : LogMoments A E σ 3 P) (hx : σ false false = 1) (hy : σ true true = 1)
    (hc : σ false true = -1) :
    ProbabilityTheory.covariance (oracleResidual A E 0 false) (oracleResidual A E 0 true) P /
      √(ProbabilityTheory.covariance (oracleResidual A E 0 false) (oracleResidual A E 0 false) P *
        ProbabilityTheory.covariance (oracleResidual A E 0 true) (oracleResidual A E 0 true) P) =
      -1 / 4 := by
  rw [oracleCorrelation h (by decide) 0 Bool.false_ne_true (by simp [hx]) (by simp [hy])
    (by norm_num)]
  norm_num [hx, hy, hc]

-- End to end: two column-centered samples (-3,-1), (3,1), equal known variances,
-- both features present. Row correction reverses the positive association of the raw logs.
private def observations (i j : Bool) : ℝ :=
  (if i then 1 else -1) * (if j then 1 else 3)

example : estimatedCorrelation (fun _ : Bool ↦ {false, true}) (fun _ _ ↦ 1)
    observations false true = -1 := by
  norm_num [estimatedCorrelation, availableCorrelation, availableCovariance, centered,
    estimatedResidual, precisionWeight, expect_eq_sum_div_card, observations, Fintype.univ_bool,
    Finset.filter_insert, Finset.filter_singleton]

-- Ranking the corrected columns (rather than the raw columns) also gives -1 here.
example : estimatedRankCorrelation (fun _ : Bool ↦ {false, true}) (fun _ _ ↦ 1)
    observations false true = -1 := by
  have hpanel : (fun j : Bool ↦ univ.filter (fun _i : Bool ↦ j ∈ ({false, true} : Finset Bool))) =
      fun _ ↦ ({false, true} : Finset Bool) := by
    funext j; cases j <;> decide
  unfold estimatedRankCorrelation
  rw [hpanel]
  norm_num [availableCorrelation, availableCovariance, centered, midrank, estimatedResidual,
    precisionWeight, expect_eq_sum_div_card, observations, Finset.filter_insert, filter_singleton]

-- With one feature, normalization removes its whole row; the estimate need not recover truth.
example (b : Bool → Unit → ℝ) : estimatedCorrelation (fun _ ↦ {()}) (fun _ _ ↦ 1) b () () = 0 := by
  simp [estimatedCorrelation, availableCorrelation, availableCovariance, centered,
    estimatedResidual, precisionWeight]
