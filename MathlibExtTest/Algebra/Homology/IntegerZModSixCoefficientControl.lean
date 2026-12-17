/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public meta import Mathlib.Tactic.NormNum

/-!
# Integer-ground control for six-torsion coefficients

The actual reduction from integers to `ZMod 6` is surjective. Its target has
zero divisors and is nonflat as an integer module, because the relation
`6 • 1 = 0` cannot be a trivial relation. The same torsion relation rules out
an additive section of reduction.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace IntegerZModSixCoefficientControl

private abbrev T := ZMod 6
private def reduction : ℤ →+* T := Int.castRingHom T

/-- The actual integer reduction is onto. -/
theorem reduction_surjective : Function.Surjective reduction := by
  intro x
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨n, rfl⟩

/-- The target coefficient ring has genuine nonzero zero divisors. -/
theorem target_zero_divisors : (2 : T) ≠ 0 ∧ (3 : T) ≠ 0 ∧ (2 : T) * 3 = 0 := by
  norm_num

/-- This coefficient relation uses the actual canonical integer action. -/
theorem six_torsion : (6 : ℤ) • (1 : T) = 0 := by norm_num

/-- The torsion coefficient module is nonflat over the integer ground ring. -/
theorem coefficient_not_flat : ¬ Module.Flat ℤ T := by
  intro h
  letI : Module.Flat ℤ T := h
  have hrel : ∑ i : Fin 1, (6 : ℤ) • (1 : T) = 0 := by simp [six_torsion]
  obtain ⟨k, a, y, hx, ha⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
      (f := fun _ : Fin 1 => (6 : ℤ)) (x := fun _ : Fin 1 => (1 : T)) hrel
  have hzero (j : Fin k) : a 0 j = 0 := by
    have hj : (6 : ℤ) * a 0 j = 0 := by simpa using ha j
    exact (mul_eq_zero.mp hj).resolve_left (by norm_num)
  have h1 := hx (0 : Fin 1)
  simp only [hzero, zero_smul, Finset.sum_const_zero] at h1
  norm_num at h1

/-- Reduction has no additive section, as witnessed by the same torsion. -/
theorem reduction_no_additive_section :
    ¬ ∃ s : T →+ ℤ, reduction.toAddMonoidHom.comp s = AddMonoidHom.id T := by
  rintro ⟨s, hs⟩
  have h6 := congrArg s six_torsion
  simp only [map_zsmul, map_zero] at h6
  have hz : s 1 = 0 := by
    have hmul : (6 : ℤ) * s 1 = 0 := by simpa only [zsmul_eq_mul] using h6
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have h1 := congrArg (fun f : T →+ T => f 1) hs
  change reduction (s 1) = 1 at h1
  rw [hz, map_zero] at h1
  norm_num at h1

end IntegerZModSixCoefficientControl
