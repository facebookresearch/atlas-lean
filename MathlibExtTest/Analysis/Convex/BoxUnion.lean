/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.BoxUnion
import Mathlib.Basic.Real.Basic

open ConvexBoxUnion Set

-- Lebl II, Exercise 8.1.13: two overlapping plane rectangles, neither containing the other.
example : ∃ A B : Set (Bool → ℝ), Convex ℝ A ∧ Convex ℝ B ∧ (A ∩ B).Nonempty ∧
    ¬ Convex ℝ (A ∪ B) := by
  let u : Bool → ℝ := fun i => if i then 1 else 2
  let v : Bool → ℝ := fun i => if i then 2 else 1
  have hu : 0 ≤ u := by intro i; cases i <;> norm_num [u]
  have hv : 0 ≤ v := by intro i; cases i <;> norm_num [v]
  refine ⟨Icc 0 u, Icc 0 v, convex_Icc _ _, convex_Icc _ _,
    ⟨0, left_mem_Icc.mpr hu, left_mem_Icc.mpr hv⟩, fun h => ?_⟩
  obtain H | H := ((convex_iff_coordinates hu hv).mp h).2 false true (by decide)
  · have := (Icc_subset_Icc_iff (hu false)).mp H; norm_num [u, v] at this
  · have := (Icc_subset_Icc_iff (hv true)).mp H; norm_num [u, v] at this

-- Two rectangles touching along their common full face give precisely the bounding box.
example : let u : Bool → ℚ := fun i => if i then 1 else 0
    let v : Bool → ℚ := fun i => if i then 2 else 1
    Icc 0 (1 : Bool → ℚ) ∪ Icc u v = Icc (0 ⊓ u) (1 ⊔ v) := by
  dsimp only
  let u : Bool → ℚ := fun i => if i then 1 else 0
  let v : Bool → ℚ := fun i => if i then 2 else 1
  have hu : (0 : Bool → ℚ) ≤ 1 := fun _ => zero_le_one
  have hv : u ≤ v := by intro i; cases i <;> norm_num [u, v]
  apply (convex_iff_bounding_box hu hv).mp
  apply (convex_iff_nested_or_one_coordinate hu hv).mpr
  refine Or.inr (Or.inr ⟨true, by norm_num [u], by norm_num [v], ?_⟩)
  intro j hj; cases j <;> simp_all [u, v]

-- In one coordinate there is no cross-coordinate obstruction, but a genuine gap is fatal.
example : ¬ Convex ℝ (Icc (fun _ : Unit => (0 : ℝ)) (fun _ => 1) ∪
    Icc (fun _ => 2) (fun _ => 2)) := by
  intro h
  have H := ((convex_iff_coordinates (fun _ => zero_le_one) (fun _ => le_rfl)).mp h).1 ()
  norm_num at H

-- The degenerate box {0} is nested; no restriction on the index set is needed.
example {ι : Type*} : Convex ℝ (Icc (0 : ι → ℝ) 0 ∪ Icc 0 1) := by
  have h : (0 : ι → ℝ) ≤ 1 := fun _ => zero_le_one
  exact (convex_iff_nested_or_one_coordinate le_rfl h).mpr (Or.inl (Icc_subset_Icc le_rfl h))
