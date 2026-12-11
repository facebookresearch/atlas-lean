/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Winnow1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for WINNOW1 and Littlestone's mistake bound

* WINNOW1 with `α = 2` and `θ = 3` on three variables: from the unit weights, the instance
  `(1, 0, 0)` has active weight sum `1 < 3`, so WINNOW1 predicts `0`; with the label `1` the active
  weight is promoted to `2`, and with the label `0` nothing changes. The instance `(1, 1, 1)` has
  active weight sum `3`, a tie, so with the tie bit `1` and the label `0` every weight is
  eliminated.
* The mistake bound with `n = 4`, a single relevant variable, `α = 2` and `θ = 4` is
  `2 (log₂ 4 + 1) + 1 = 7`, for every consistent sequence, whatever its length.
-/

@[expose] public section

open Cslib.MachineLearning.Winnow1 Cslib.MachineLearning.OnlineClassification

namespace CSLibExtTest.MachineLearning.Winnow1

/-- The instance `(1, 0, 0)`. -/
def xOne : Fin 3 → Bool := ![true, false, false]

/-- The instance `(1, 1, 1)`. -/
def xAll : Fin 3 → Bool := fun _ => true

-- The active weight sum of the unit weights at `(1, 0, 0)` is `1`.
theorem activeSum_one_xOne : activeSum (fun _ => (1 : ℝ)) xOne = 1 := by
  rw [activeSum, Finset.sum_filter, Fin.sum_univ_three]
  simp [xOne]

-- The active weight sum of the unit weights at `(1, 1, 1)` is `3`.
theorem activeSum_one_xAll : activeSum (fun _ => (1 : ℝ)) xAll = 3 := by
  rw [activeSum, Finset.sum_filter, Fin.sum_univ_three]
  norm_num [xAll]

/-- A false negative promotes the active weight. -/
example : (winnow1 (n := 3) 2 3 false one_lt_two (by norm_num)).weights [(xOne, true)] =
    ![2, 1, 1] := by
  have h := (winnow1 (n := 3) 2 3 false one_lt_two (by norm_num)).update [] xOne true
  rw [List.nil_append] at h
  rw [h, (winnow1 (n := 3) 2 3 false one_lt_two (by norm_num)).predict_eq,
    (winnow1 (n := 3) 2 3 false one_lt_two (by norm_num)).init]
  rw [activeSum_one_xOne]
  funext i
  fin_cases i <;> norm_num [xOne]

/-- A correct prediction leaves the weights unchanged. -/
example : (winnow1 (n := 3) 2 3 false one_lt_two (by norm_num)).weights [(xOne, false)] =
    fun _ => 1 := by
  have h := (winnow1 (n := 3) 2 3 false one_lt_two (by norm_num)).update [] xOne false
  rw [List.nil_append] at h
  rw [h, (winnow1 (n := 3) 2 3 false one_lt_two (by norm_num)).predict_eq,
    (winnow1 (n := 3) 2 3 false one_lt_two (by norm_num)).init]
  rw [activeSum_one_xOne]
  norm_num

/-- At a tie, the tie bit `1` predicts `1`; with the label `0` every active weight is
eliminated. -/
example : (winnow1 (n := 3) 2 3 true one_lt_two (by norm_num)).weights [(xAll, false)] =
    fun _ => 0 := by
  have h := (winnow1 (n := 3) 2 3 true one_lt_two (by norm_num)).update [] xAll false
  rw [List.nil_append] at h
  rw [h, (winnow1 (n := 3) 2 3 true one_lt_two (by norm_num)).predict_eq,
    (winnow1 (n := 3) 2 3 true one_lt_two (by norm_num)).init]
  rw [activeSum_one_xAll]
  funext i
  norm_num [xAll]

/-- With four variables, one of them relevant, `α = 2` and `θ = 4`, WINNOW1 makes at most `7`
mistakes on every consistent sequence. -/
example (tie : Bool) (ex : List ((Fin 4 → Bool) × Bool))
    (hlabel : ∀ e ∈ ex, e.2 = monotoneDisjunction {0} e.1) :
    (mistakes (winnow1 (n := 4) 2 4 tie one_lt_two (by norm_num)).predict ex : ℝ) ≤ 7 := by
  have h := (winnow1_mistakes_le tie {0} ex hlabel).2.1 (by norm_num)
  have hlog : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [hlog] at h
  norm_num at h
  simpa using h

end CSLibExtTest.MachineLearning.Winnow1
