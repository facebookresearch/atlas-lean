/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProductEstimator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Product-estimator tests

The tests distinguish multiplying the individual success rates from pooling the
samples, and cover zero-success and empty cases.
-/

namespace MathlibExt.Probability.ProductEstimator.Tests

private def twoStages : Fin 2 → Fin 3 → Bool := ![![true, true, false], ![false, false, true]]

example : successFraction (twoStages 0) = 2 / 3 := by
  unfold successFraction
  rw [Fin.sum_univ_three]
  norm_num [twoStages]

example : successFraction (twoStages 1) = 1 / 3 := by
  unfold successFraction
  rw [Fin.sum_univ_three]
  norm_num [twoStages]

-- The pooled success fraction of these batches would be 1/2, not 2/9.
example : estimate twoStages = 2 / 9 := by
  norm_num [twoStages, estimate, successFraction, Fin.prod_univ_succ, Fin.sum_univ_succ]

example : estimate (![![true, true], fun _ => false] : Fin 2 → Fin 2 → Bool) = 0 := by
  apply estimate_eq_zero_of_no_success _ 1
  intro j
  rfl

example : successFraction (fun _ : Fin 3 => true) = 1 := by
  apply successFraction_eq_one_of_all_true (by decide)
  intro j
  rfl

example : successFraction (fun _ : Fin 0 => true) = 0 := by
  simp [successFraction]

example : estimate (fun (_ : Fin 0) (_ : Fin 3) => false) = 1 := by
  simp [estimate]

end MathlibExt.Probability.ProductEstimator.Tests
