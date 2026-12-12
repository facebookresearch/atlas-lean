/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ChowMarginError
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n k : ℕ} (p g : BoolCube n → ℝ) (deg : MultilinearDegreeLE n p k)
    (sg : ∀ x, g x = 1 ∨ g x = -1) {t : ℝ} (pos : 0 < t) (gap : ∀ x, t ≤ |p x|)
    (same : ∀ S : Finset (Fin n), S.card ≤ k →
      boolFourierCoeff n (fun x => if 0 ≤ p x then 1 else -1) S = boolFourierCoeff n g S) :
    boolDist (fun x => if 0 ≤ p x then 1 else -1) g ≤ 0 := by
  have le := (chow_margin_error p g deg sg).2 0 t le_rfl pos (fun S h => by
    rw [same S (mem_filter.mp h).2]; simp)
  simpa only [not_lt.mpr (gap _),ite_false,Finset.expect_const_zero,zero_mul,zero_div,add_zero]
    using le
