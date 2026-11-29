/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ListSelection

/-!
# Tests for drawing from a finite distribution with one uniform variable

The empty list gives the default, the first element is selected below its weight, a
concrete two-point distribution is drawn with the right probabilities, and an element of
weight `0` is never selected.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MathlibExtTest.Probability.Distributions.ListSelection

/-- The empty list selects the default. -/
example (p : Bool → ℝ) (v : ℝ) : listSelect true p [] v = true := rfl

/-- A value below the weight of the head selects the head. -/
example (v : ℝ) (hv : v ≤ 1 / 4) :
    listSelect true (fun b => if b then 3 / 4 else 1 / 4) [false, true] v = false := by
  simp only [listSelect, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left hv]

/-- The weights `1/4` and `3/4`: the set of `v ∈ (0, 1]` selecting `false` has length `1/4`. -/
example : volume ({v | finSelect true (fun b : Bool => if b then 3 / 4 else 1 / 4) v = false} ∩
    Ioc 0 1) = ENNReal.ofReal (1 / 4) := by
  have h := volume_finSelect_eq (d := true) (p := fun b : Bool => if b then (3 / 4 : ℝ) else 1 / 4)
    (fun b => by cases b <;> norm_num) (by simp; norm_num) false
  simpa using h

/-- An element of weight `0` is selected only on a null set. -/
example : volume ({v | finSelect true (fun b : Bool => if b then 1 else 0) v = false} ∩
    Ioc 0 1) = 0 := by
  have h := volume_finSelect_eq (d := true) (p := fun b : Bool => if b then (1 : ℝ) else 0)
    (fun b => by cases b <;> norm_num) (by simp) false
  simpa using h

end MathlibExtTest.Probability.Distributions.ListSelection
