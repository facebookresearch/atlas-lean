/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.AvailableCases
import Mathlib.Tactic.NormNum

/-! # Available-case statistics on small sample panels -/

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.AvailableCases

set_option linter.privateModule false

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

-- Empty panels are not measured covariances, correlations, or ranks.
example (x : ℕ → ℝ) (i : ℕ) : centered ∅ x i = x i ∧ midrank ∅ x i = 1 / 2 := by
  simp [centered, midrank]

example : availableCovariance (fun j : Bool ↦ if j then {1} else {0} : Bool → Finset ℕ)
    values false true = 0 := by
  norm_num [availableCovariance]

-- The empty-panel variance theorem has no support witness to supply.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (K : ℝ) : Var[fun ω ↦ (∅ : Finset ℕ).expect (fun j ↦ X j ω); P] ≤ 0 := by
  simpa only [card_empty, Nat.cast_zero, div_zero, sum_empty, zero_pow (by decide : 2 ≠ 0),
    add_zero] using variance_finset_expect_le (P := P) (∅ : Finset ℕ) X (by simp) K (by simp)

-- At n = 0 the only possible strict threshold is negative. The empty intersection has
-- probability one, as does the exponential bound; this calls the theorem at the endpoint.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Fin 0 → Set Ω) (hi : iIndepSet H P) : P.real (⋂ i, (H i)ᶜ) ≤ 1 := by
  simpa only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero] using
    probReal_iInter_compl_le_exp (P := P) H (δ := -1) (by norm_num)
      (fun i ↦ Fin.elim0 i) hi

-- The two probability bounds can be used from the foundation library without importing
-- the log-abundance model. The signed variance inequality still works for one observation.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) (K : ℝ) (h : Var[X; P] ≤ K) :
    Var[fun ω ↦ ({0} : Finset ℕ).expect (fun _ ↦ X ω); P] ≤ K := by
  simpa using variance_finset_expect_le (P := P) ({0} : Finset ℕ)
    (fun _ ↦ X) (fun _ _ ↦ hX) K (fun _ _ ↦ h)

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Fin 2 → Set Ω) (hm : ∀ i, MeasurableSet (H i)) (hi : iIndepSet H P)
    (h : 1 / 2 < (P.real (H 0) + P.real (H 1)) / 2) :
    P.real (⋂ i, (H i)ᶜ) ≤ Real.exp (-1) := by
  simpa using
    probReal_iInter_compl_le_exp (P := P) (n := 2) H (δ := 1 / 2)
      (by simpa [Fin.sum_univ_two] using h) hm hi
