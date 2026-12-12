/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Polymatroids

open MathlibExt.Combinatorics.Polymatroids

private def cardRank (S : Finset Bool) : ℝ := S.card

-- The negative vector obeys all rank inequalities but is not in the polymatroid.
example : (fun _ : Bool => (-1 : ℝ)) ∈ submodularPolyhedron cardRank := by
  intro S
  simp only [cardRank, Finset.sum_const, nsmul_eq_mul]
  linarith [Nat.cast_nonneg (α := ℝ) S.card]

example : (fun _ : Bool => (-1 : ℝ)) ∉ polymatroid cardRank := by
  intro h
  have hnonneg := h.2 false
  norm_num at hnonneg

-- The zero point is in the polymatroid, but its total sum is not tight.
example : (fun _ : Bool => (0 : ℝ)) ∈ polymatroid cardRank := by
  refine ⟨?_, fun _ => le_rfl⟩
  intro S
  simp [cardRank]

example : (fun _ : Bool => (0 : ℝ)) ∉ basePolyhedron cardRank := by
  intro h
  have htotal := h.2
  norm_num [cardRank] at htotal

example : (fun _ : Bool => (1 : ℝ)) ∈ basePolyhedron cardRank := by
  refine ⟨?_, by simp [cardRank]⟩
  intro S
  simp [cardRank]

-- Both the lower and upper bounds are sharp for the modular cardinality rank.
example {x : Bool → ℝ} (hx : x ∈ basePolyhedron cardRank) (e : Bool) : x e = 1 := by
  obtain ⟨hl, hu⟩ := basePolyhedron_coordinate_bounds hx e
  simp [cardRank] at hl hu
  linarith
