/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.SerreRelativeLifting

/-! # Tests for relative homotopy lifting -/

open ContinuousMap Metric Set Topology
open scoped unitInterval

namespace MathlibExtTest.SerreRelativeLifting

private abbrev p := (ContinuousMap.fst : C(ℝ × ℝ, ℝ))
private theorem lifts : p.IsSerreFibration := by
  intro n g H h
  exact ⟨H.prodMk (ContinuousMap.snd.comp (g.comp ContinuousMap.snd)),
    fun x ↦ Prod.ext (h x) rfl, fun _ ↦ rfl⟩

private abbrev V := EuclideanSpace ℝ (Fin 1)
private noncomputable abbrev D := closedBall (0 : V) 1
private noncomputable abbrev horn := {z : I × D | z.1 = 0 ∨ ‖z.2.val‖ = 1}
private noncomputable def pole (v : ℝ) (h : |v| = 1) : D :=
  ⟨EuclideanSpace.single 0 v, mem_closedBall_zero_iff.mpr (by simp [Real.norm_eq_abs, h])⟩
private theorem pole_norm (v : ℝ) (h : |v| = 1) : ‖(pole v h).val‖ = 1 := by
  simp [pole, Real.norm_eq_abs, h]

-- The projection does not determine the second coordinate. The two side lifts move in
-- opposite directions, and the bottom lift takes value one at the center. All are retained.
example : ∃ L : C(I × D, ℝ × ℝ), (∀ z, (L z).1 = (z.1 : ℝ)) ∧
    (L (0, ⟨0, mem_closedBall_self zero_le_one⟩)).2 = 1 ∧
    (∀ t, (L (t, pole 1 (by norm_num))).2 = 2 * (t : ℝ)) ∧
    ∀ t, (L (t, pole (-1) (by norm_num))).2 = -(2 * (t : ℝ)) := by
  let H : C(I × D, ℝ) := ⟨fun z ↦ (z.1 : ℝ), continuous_subtype_val.comp continuous_fst⟩
  let data : C(horn, ℝ × ℝ) := ⟨fun z ↦ ((z.val.1 : ℝ),
    2 * (z.val.1 : ℝ) * z.val.2.val 0 + (1 - ‖z.val.2.val‖)), by fun_prop⟩
  obtain ⟨L, hL, hf⟩ := IsSerreFibration.iff_lift_diskCylinder.mp lifts 1 H data (fun _ ↦ rfl)
  refine ⟨L, hL, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa [data] using congrArg Prod.snd (hf ⟨(0, ⟨0, mem_closedBall_self zero_le_one⟩), Or.inl rfl⟩)
  · have h := congrArg Prod.snd (hf ⟨(t, pole 1 (by norm_num)), Or.inr (pole_norm 1 (by norm_num))⟩)
    simpa [data, pole, Real.norm_eq_abs] using h
  · have h := congrArg Prod.snd (hf ⟨(t, pole (-1) (by norm_num)), Or.inr (pole_norm (-1) (by norm_num))⟩)
    simpa [data, pole, Real.norm_eq_abs] using h

-- The zero-dimensional disk has no side. Lifting the track 0 to 1 would force the point
-- mapping to zero to have image one as well: a continuous projection need not be Serre.
example : ¬ (ContinuousMap.const Unit (0 : ℝ)).IsSerreFibration := by
  intro hp
  let H : C(I × closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1, ℝ) :=
    ⟨fun z ↦ (z.1 : ℝ), continuous_subtype_val.comp continuous_fst⟩
  obtain ⟨L, hL, -⟩ := IsSerreFibration.iff_lift_diskCylinder.mp hp 0 H (.const _ ()) (by
    rintro ⟨⟨t, x⟩, ht | hx⟩
    · change t = 0 at ht; simp [H, ht]
    · have e : x.val = 0 := Subsingleton.elim _ _; simp [e] at hx)
  exact zero_ne_one (show (0 : ℝ) = 1 from hL (1, ⟨0, mem_closedBall_self zero_le_one⟩))

end MathlibExtTest.SerreRelativeLifting
