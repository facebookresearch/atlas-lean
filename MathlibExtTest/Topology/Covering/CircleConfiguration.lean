/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.CircleConfiguration
import Mathlib.Tactic

noncomputable section

open CircleConfiguration
open MathlibExt.GameTheory.PerturbedBestResponse (simplexInterior)

namespace CircleConfigurationTest

-- The starting mark, not a fixed external angle, determines the first gap.
private def lengths : ↥(simplexInterior (Fin 3)) := ⟨![1 / 8, 1 / 4, 5 / 8], by
  constructor
  · intro i; fin_cases i <;> norm_num
  · rw [Fin.sum_univ_three]; norm_num⟩

private def triangle : Marked 3 := gapCoordinates.symm (0, lengths)

private lemma initial : gapCoordinates triangle = (0, lengths) :=
  gapCoordinates.apply_symm_apply _

example : gapLength triangle 0 = 1 / 8 := by rw [gapLength_apply, initial]; norm_num [lengths]

-- Same unordered triangle, different physical mark; the next gap is now one quarter.
example : forget (advance (1 : ZMod 3) • triangle) = forget triangle ∧
    advance (1 : ZMod 3) • triangle ≠ triangle ∧
    gapLength (advance (1 : ZMod 3) • triangle) 0 = 1 / 4 := by
  refine ⟨deck.proj_smul .., ?_, ?_⟩
  · intro h; have e := (mark_eq_iff 1 0 triangle).mp (h.trans (advance_zero triangle).symm)
    exact one_ne_zero e
  · rw [gap_advance, zero_add, gapLength_apply, initial]; change lengths.val (1 : Fin 3) = _; rfl

example : (gapCoordinates (advance (1 : ZMod 3) • triangle)).1 =
    (↑(1 / 3 : ℝ) : UnitAddCircle) := by
  rw [center_advance, initial]; change 0 + ZMod.toAddCircle (1 : ZMod 3) = _
  rw [zero_add, show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) from rfl, ZMod.toAddCircle_natCast]; norm_num

-- The first positive step moves the physical point by 1/8, not by a uniform third of a turn.
example : (advance (1 : ZMod 3) • triangle).val.2 =
    triangle.val.2 + (↑(1 / 8 : ℝ) : UnitAddCircle) := by
  rw [successor_point, gapLength_apply, initial]; rfl

private abbrev x : forget ⁻¹' {forget triangle} := ⟨triangle, rfl⟩

-- A negative turn reads the preceding gap, not the next. Three turns return the mark.
example : gapLength
    ((covering.monodromy ((windingEquiv (forget triangle)).symm
      (Multiplicative.ofAdd (-1))).asHom x).val) 0 = 5 / 8 := by
  rw [winding_transport, gap_advance, zero_add, gapLength_apply]; change
    (gapCoordinates triangle).2.val _ = _
  rw [initial]; norm_num [lengths]

example : (covering.monodromy ((windingEquiv (forget triangle)).symm
    (Multiplicative.ofAdd 3)).asHom x).val = triangle := by
  rw [winding_transport, show ((3 : ℤ) : ZMod 3) = 0 by decide, advance_zero]

-- For two points the polygon over total zero is precisely the pair ±1/4, not a double zero.
example : (↑(1 / 4 : ℝ) : UnitAddCircle) ∈ points (polygon (n := 2) 0) ∧
    (0 : UnitAddCircle) ∉ points (polygon (n := 2) 0) := by
  rw [polygon_points, polygon_points, Fin.sum_univ_two]
  norm_num [← AddCircle.coe_nsmul, nsmul_eq_mul]
  constructor
  · apply eq_neg_of_add_eq_zero_left; rw [← AddCircle.coe_add]
    norm_num [AddCircle.coe_period]
  · intro h; obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    simp only [zsmul_eq_mul, mul_one] at hz
    have h₀ : (0 : ℤ) < z := by exact_mod_cast (show (0 : ℝ) < z by rw [hz]; norm_num)
    have h₁ : z < (1 : ℤ) := by exact_mod_cast (show (z : ℝ) < 1 by rw [hz]; norm_num)
    omega

example (q : UnitAddCircle) (t : unitInterval) :
    deformation (t, polygon (n := 3) q) = polygon q ∧ total (polygon (n := 3) q) = q :=
  ⟨deformation_fixes .., polygon_total ..⟩

example : (∃ s : C(Base 1, Marked 1), ∀ b, forget (s b) = b) ∧
    ¬ ∃ s : C(Base 3, Marked 3), ∀ b, forget (s b) = b := by
  exact ⟨section_iff.mpr rfl, fun h ↦ (by decide : (3 : ℕ) ≠ 1) (section_iff.mp h)⟩

end CircleConfigurationTest
