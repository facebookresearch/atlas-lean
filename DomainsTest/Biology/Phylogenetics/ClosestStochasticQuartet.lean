/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.ClosestStochasticQuartet

/-! The three splits distinguish a nonzero interior change. A vertex row gives a
permutation other than the identity; a uniform row does not give any permutation. -/

open Phylogenetics.KimuraQuartet

example : line 0 (1,0) = ![0,(1,0),(1,0)] ∧ line 1 (1,0) = ![(1,0),0,(1,0)] ∧
    line 2 (1,0) = ![(1,0),(1,0),0] := by decide

example (m : Base → ℝ) : interior 0 m (0, ![0,(1,0),(1,0)]) = m (1,0) / 4 := by
  rw [interior_apply]
  exact ite_eq_left (by decide)

example (m : Base → ℝ) : interior 0 m (0, ![(1,0),0,(1,0)]) = 0 := by
  rw [interior_apply]
  exact ite_eq_right (by decide)

example (k : Base) : IsPermutationRow (fun j => if k = j then 1 else 0) := by
  refine ⟨Equiv.addRight k, fun i j => ?_⟩
  change (if k = j-i then (1:ℝ) else 0) = if i+k = j then 1 else 0
  simp only [eq_sub_iff_add_eq, add_comm k i]

example : ¬ IsPermutationRow (fun _ => 1/4) := by
  rintro ⟨σ, h⟩
  have := h 0 (σ 0)
  norm_num at this
