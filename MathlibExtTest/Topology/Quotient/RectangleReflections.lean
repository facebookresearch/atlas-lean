/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Quotient.RectangleReflections.Cover
import Mathlib.Tactic

/-!
# Reflection generators, quotient classes, and the two different exceptional sets
-/

noncomputable section
open Set Metric Complex Topology Topology.RectangleReflections DihedralGroup
namespace RectangleReflectionTest

private def j : Circle := ⟨I,mem_sphere_zero_iff_norm.mpr norm_I⟩
private def edge : board := ⟨(1,0),(board_iff _).mpr ⟨by norm_num,by norm_num⟩⟩
private def middle : board := ⟨(0,0),(board_iff _).mpr ⟨by norm_num,by norm_num⟩⟩

example (x y : ℝ) : motion 2 3 (sr (-1),1) (x,y) = (4-x,y) := by
  convert (side_actions 2 3 x y).2.1 using 1; norm_num
example (x y : ℝ) : motion 2 3 (1,sr (-1)) (x,y) = (x,6-y) := by
  convert (side_actions 2 3 x y).2.2.2 using 1; norm_num
example : (sr 0,sr 0) ∈ even := rfl
example : (sr 0,r 0) ∉ even := by change ¬ true = false; decide
example : even.index = 2 := index_two
example (u : chamber 2 3) : full_quotient (by norm_num) (by norm_num) (Quotient.mk _ u.val) = u :=
  returns_chamber _ _ _
example : Nonempty (Quotient (orbits 2 3 even) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  even_sphere (by norm_num) (by norm_num)
example : marks (j,j) = marks (j⁻¹,j⁻¹) := (marks_eq _ _).mpr (Or.inr rfl)
example : marks (j,j) ≠ marks (j,j⁻¹) := by
  intro h; have c := congrArg (fun p : pillow => p.val.2) h
  change j.val.im * j.val.im = j.val.im * (j⁻¹ : Circle).val.im at c
  rw [Circle.coe_inv_eq_conj,conj_im] at c; norm_num [j] at c
example : (marks ⁻¹' {marks (1,-1)}).ncard = 1 :=
  ((torus_fibers.2 _).1 ⟨Or.inl rfl,Or.inr rfl⟩)
example : (marks ⁻¹' {marks (1,j)}).ncard = 2 := by
  apply (torus_fibers.2 _).2; intro h
  have k := congrArg (fun p : Circle × Circle => p.2.val.im) ((corner_iff _).mp h)
  change j.val.im = (j⁻¹ : Circle).val.im at k
  rw [Circle.coe_inv_eq_conj,conj_im] at k; norm_num [j] at k
example : (forgetFace ⁻¹' {edge}).ncard = 1 := by simp [folded_fibers,edge,Prod.norm_def]
example : (forgetFace ⁻¹' {middle}).ncard = 2 := by simp [folded_fibers,middle,Prod.norm_def]
example : (marks '' corners).ncard = 4 := four_values
example : ¬ IsEvenlyCovered marks (marks (1,1)) (marks ⁻¹' {marks (1,1)}) := by
  rw [evenly_covered_iff]; exact not_not_intro ⟨(1,1),⟨Or.inl rfl,Or.inl rfl⟩,rfl⟩
example : torus 2 3 (6,-3) ∈ corners :=
  (half_periods (by norm_num) (by norm_num) _).mpr ⟨3,-1,by norm_num⟩

end RectangleReflectionTest
