/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.LaueBragg
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-!
# Tests for the Laue–Bragg equivalence

A cubic lattice of side 2 with wavelength 2 admits backscattering at glancing angle `π / 2`
with order 2 and perpendicular wavevectors at glancing angle `π / 4` with order 1.

## Main results

- `PhyslibExtTest.CondensedMatter.LaueBragg.back_test` and
  `PhyslibExtTest.CondensedMatter.LaueBragg.right_test` exercise both directions of
  `PhyslibExt.Physics.laue_iff_bragg` with concrete Laue and Bragg witnesses.
- `PhyslibExtTest.CondensedMatter.LaueBragg.back_consequences` and
  `PhyslibExtTest.CondensedMatter.LaueBragg.right_consequences` check the index, bisection,
  reflection and spacing conclusions in these configurations.
-/

namespace PhyslibExtTest.CondensedMatter.LaueBragg

open Real InnerProductGeometry
open Crystallography Crystallography.BravaisLattice
open scoped RealInnerProductSpace

private noncomputable def cubic : BravaisLattice := simpleCubic 2 (by norm_num)
private lemma cubic_reciprocal (h : Fin 3 → ℤ) :
    cubic.reciprocalVector h = WithLp.toLp 2 (fun i => (h i : ℝ) / 2) := by
  ext i
  fin_cases i <;> simp [cubic, reciprocalVector, crystReciprocal, simpleCubic, Matrix.inv_smul,
    Matrix.col, Fin.sum_univ_three, smul_eq_mul, div_eq_mul_inv]
private noncomputable def axis (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i π
private lemma axis_norm (i : Fin 3) : ‖axis i‖ = 2 * π / 2 := by
  simp [axis, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos pi_pos]
private lemma axis_ne_zero (i : Fin 3) : axis i ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [axis_norm]
  positivity
private lemma back_angle : angle (axis 0) (-axis 0) = 2 * (π / 2) := by
  rw [angle_self_neg_of_ne_zero (axis_ne_zero 0)]
  ring
private lemma back_ne : -axis 0 ≠ axis 0 := by
  intro h
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  simp [axis] at hi
  linarith [pi_pos]
private lemma back_laue : (![-2, 0, 0] : Fin 3 → ℤ) ≠ 0 ∧
    -axis 0 - axis 0 = (2 * π) • cubic.reciprocalVector ![-2, 0, 0] := by
  refine ⟨by decide, ?_⟩
  rw [cubic_reciprocal]
  ext i
  fin_cases i <;> simp [axis]
  ring
private lemma back_spacing : cubic.interplanarSpacing ![-1, 0, 0] = 2 := by
  rw [cubic, spacing_simpleCubic 2 (by norm_num) _ (by decide)]
  norm_num
private lemma back_bragg : Finset.univ.gcd (![-1, 0, 0] : Fin 3 → ℤ) = 1 ∧
    1 ≤ (2 : ℤ) ∧
    (∃ c : ℝ, 0 < c ∧ -axis 0 - axis 0 = c • cubic.reciprocalVector ![-1, 0, 0]) ∧
    2 * cubic.interplanarSpacing ![-1, 0, 0] * sin (π / 2) = ((2 : ℤ) : ℝ) * 2 := by
  refine ⟨by decide, by norm_num, ⟨4 * π, by positivity, ?_⟩, ?_⟩
  · rw [cubic_reciprocal]
    ext i
    fin_cases i <;> simp [axis]
    ring
  · rw [back_spacing, sin_pi_div_two]
    norm_num
private lemma back_interval : 2 * (π / 2) ∈ Set.Ioc (0 : ℝ) π := by
  constructor <;> linarith [pi_pos]
private lemma back_test :
    (∃ (h₀ : Fin 3 → ℤ) (n : ℤ), Finset.univ.gcd h₀ = 1 ∧ 1 ≤ n ∧
      (∃ c : ℝ, 0 < c ∧ -axis 0 - axis 0 = c • cubic.reciprocalVector h₀) ∧
      2 * cubic.interplanarSpacing h₀ * sin (π / 2) = (n : ℝ) * 2) ∧
    (∃ h : Fin 3 → ℤ, h ≠ 0 ∧ -axis 0 - axis 0 = (2 * π) • cubic.reciprocalVector h) := by
  have hthm := PhyslibExt.Physics.laue_iff_bragg cubic (by norm_num : (0 : ℝ) < 2)
    (axis 0) (-axis 0) (axis_norm 0) (by simpa using axis_norm 0)
    back_ne back_interval back_angle
  exact ⟨hthm.1.mp ⟨![-2, 0, 0], back_laue⟩,
    hthm.1.mpr ⟨![-1, 0, 0], 2, back_bragg⟩⟩
private lemma back_consequences :
    (![-2, 0, 0] : Fin 3 → ℤ) = (2 : ℤ) • (![-1, 0, 0] : Fin 3 → ℤ) ∧
    angle (-axis 0) (cubic.reciprocalVector ![-1, 0, 0]) = 0 ∧
    angle (cubic.reciprocalVector ![-1, 0, 0]) (-axis 0) = 0 ∧
    (ℝ ∙ cubic.reciprocalVector ![-1, 0, 0])ᗮ.reflection (axis 0) = -axis 0 ∧
    cubic.interplanarSpacing ((2 : ℤ) • (![-1, 0, 0] : Fin 3 → ℤ)) = 1 ∧
    ((2 : ℤ) • (![-1, 0, 0] : Fin 3 → ℤ) ≠ 0 ∧ -axis 0 - axis 0 =
      (2 * π) • cubic.reciprocalVector ((2 : ℤ) • (![-1, 0, 0] : Fin 3 → ℤ))) ∧
    2 * cubic.interplanarSpacing ((2 : ℤ) • (![-1, 0, 0] : Fin 3 → ℤ)) * sin (π / 2) = 2 ∧
    (ℝ ∙ cubic.reciprocalVector ((2 : ℤ) • (![-1, 0, 0] : Fin 3 → ℤ)))ᗮ.reflection
      (axis 0) = -axis 0 := by
  have hthm := PhyslibExt.Physics.laue_iff_bragg cubic (by norm_num : (0 : ℝ) < 2)
    (axis 0) (-axis 0) (axis_norm 0) (by simpa using axis_norm 0)
    back_ne back_interval back_angle
  simpa only [sub_self, back_spacing, Int.cast_ofNat, Nat.cast_ofNat,
    div_self (by norm_num : (2 : ℝ) ≠ 0)]
    using hthm.2 ![-2, 0, 0] ![-1, 0, 0] 2 back_laue back_bragg
private lemma right_ne : axis 1 ≠ axis 0 := by
  intro h
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  simp [axis] at hi
  exact pi_ne_zero hi.symm
private lemma right_angle : angle (axis 0) (axis 1) = 2 * (π / 4) := by
  have hinner : ⟪axis 0, axis 1⟫ = 0 := by
    simp [axis, EuclideanSpace.inner_single_left]
  have hcos : cos (angle (axis 0) (axis 1)) = cos (π / 2) := by
    rw [cos_angle, hinner, zero_div, cos_pi_div_two]
  have h := Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    (show π / 2 ∈ Set.Icc (0 : ℝ) π by constructor <;> linarith [pi_pos]) hcos
  rw [h]
  ring
private lemma right_interval : 2 * (π / 4) ∈ Set.Ioc (0 : ℝ) π := by
  constructor <;> linarith [pi_pos]
private lemma right_laue : (![-1, 1, 0] : Fin 3 → ℤ) ≠ 0 ∧
    axis 1 - axis 0 = (2 * π) • cubic.reciprocalVector ![-1, 1, 0] := by
  refine ⟨by decide, ?_⟩
  rw [cubic_reciprocal]
  ext i
  fin_cases i <;> simp [axis]
  all_goals ring
private lemma right_spacing : cubic.interplanarSpacing ![-1, 1, 0] = sqrt 2 := by
  rw [cubic, spacing_simpleCubic 2 (by norm_num) _ (by decide)]
  norm_num
private lemma right_bragg : Finset.univ.gcd (![-1, 1, 0] : Fin 3 → ℤ) = 1 ∧
    1 ≤ (1 : ℤ) ∧
    (∃ c : ℝ, 0 < c ∧ axis 1 - axis 0 = c • cubic.reciprocalVector ![-1, 1, 0]) ∧
    2 * cubic.interplanarSpacing ![-1, 1, 0] * sin (π / 4) = ((1 : ℤ) : ℝ) * 2 := by
  refine ⟨by decide, le_rfl, ⟨2 * π, by positivity, right_laue.2⟩, ?_⟩
  rw [right_spacing, sin_pi_div_four]
  norm_num
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
private lemma right_test :
    (∃ (h₀ : Fin 3 → ℤ) (n : ℤ), Finset.univ.gcd h₀ = 1 ∧ 1 ≤ n ∧
      (∃ c : ℝ, 0 < c ∧ axis 1 - axis 0 = c • cubic.reciprocalVector h₀) ∧
      2 * cubic.interplanarSpacing h₀ * sin (π / 4) = (n : ℝ) * 2) ∧
    (∃ h : Fin 3 → ℤ, h ≠ 0 ∧ axis 1 - axis 0 = (2 * π) • cubic.reciprocalVector h) := by
  have hthm := PhyslibExt.Physics.laue_iff_bragg cubic (by norm_num : (0 : ℝ) < 2)
    (axis 0) (axis 1) (axis_norm 0) (axis_norm 1) right_ne right_interval right_angle
  exact ⟨hthm.1.mp ⟨![-1, 1, 0], right_laue⟩,
    hthm.1.mpr ⟨![-1, 1, 0], 1, right_bragg⟩⟩
private lemma right_consequences :
    (![-1, 1, 0] : Fin 3 → ℤ) = (1 : ℤ) • (![-1, 1, 0] : Fin 3 → ℤ) ∧
    angle (-axis 0) (cubic.reciprocalVector ![-1, 1, 0]) = π / 4 ∧
    angle (cubic.reciprocalVector ![-1, 1, 0]) (axis 1) = π / 4 ∧
    (ℝ ∙ cubic.reciprocalVector ![-1, 1, 0])ᗮ.reflection (axis 0) = axis 1 ∧
    cubic.interplanarSpacing ((1 : ℤ) • (![-1, 1, 0] : Fin 3 → ℤ)) = sqrt 2 ∧
    ((1 : ℤ) • (![-1, 1, 0] : Fin 3 → ℤ) ≠ 0 ∧ axis 1 - axis 0 =
      (2 * π) • cubic.reciprocalVector ((1 : ℤ) • (![-1, 1, 0] : Fin 3 → ℤ))) ∧
    2 * cubic.interplanarSpacing ((1 : ℤ) • (![-1, 1, 0] : Fin 3 → ℤ)) * sin (π / 4) = 2 ∧
    (ℝ ∙ cubic.reciprocalVector ((1 : ℤ) • (![-1, 1, 0] : Fin 3 → ℤ)))ᗮ.reflection
      (axis 0) = axis 1 := by
  have hthm := PhyslibExt.Physics.laue_iff_bragg cubic (by norm_num : (0 : ℝ) < 2)
    (axis 0) (axis 1) (axis_norm 0) (axis_norm 1) right_ne right_interval right_angle
  have hhalf : π / 2 - π / 4 = π / 4 := by ring
  simpa only [hhalf, one_smul, right_spacing, Int.cast_one, div_one]
    using hthm.2 ![-1, 1, 0] ![-1, 1, 0] 1 right_laue right_bragg

end PhyslibExtTest.CondensedMatter.LaueBragg
