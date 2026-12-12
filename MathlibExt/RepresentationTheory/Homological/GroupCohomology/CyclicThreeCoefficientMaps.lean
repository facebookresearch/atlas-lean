/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.IntegerModuloCokernel
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Actual inclusion and reduction between cyclic coefficient modules

The inclusion ℤ/3 → ℤ/9 is the factor of x ↦ 3x through the proved integer
modulo-three cofork. Reduction is the native modular cast. Their composite
is zero, while inclusion carries the unit to the nonzero element three.
Reduction annihilates every element of ℤ/9 killed by multiplication by three.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace groupCohomology.CyclicThree

abbrev Group := Multiplicative (ZMod 3)
abbrev CoefficientThree : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 3)
abbrev CoefficientNine : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 9)

def generator : Group := Multiplicative.ofAdd (1 : ZMod 3)

lemma generator_cube : generator ^ 3 = 1 := by decide

/-- The actual coefficient reduction, with the native ℤ-linear interpretation. -/
def reduction : CoefficientNine ⟶ CoefficientThree :=
  ModuleCat.ofHom ((ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)).toAddMonoidHom.toIntLinearMap)

@[simp]
lemma reduction_intCast (x : ℤ) : reduction.hom (x : ZMod 9) = (x : ZMod 3) := by
  change (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) (x : ZMod 9) = (x : ZMod 3)
  exact map_intCast _ x

def tripleCast : ModuleCat.of ℤ ℤ ⟶ CoefficientNine :=
  (3 : ℕ) • ModuleCat.integerModuloProjection 9

private lemma tripleCast_condition : ModuleCat.integerMultiple 3 ≫ tripleCast = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, tripleCast,
    ModuleCat.hom_nsmul, LinearMap.smul_apply, ModuleCat.integerMultiple_apply,
    ModuleCat.integerModuloProjection_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
  norm_num [← mul_assoc]

/-- The noninvertible inclusion is constructed by the actual cofork desc map. -/
def inclusion : CoefficientThree ⟶ CoefficientNine :=
  ModuleCat.integerModuloDesc 3 tripleCast tripleCast_condition

@[simp]
lemma inclusion_intCast (x : ℤ) : inclusion.hom (x : ZMod 3) = (3 : ZMod 9) * (x : ZMod 9) := by
  simpa only [inclusion, tripleCast, ModuleCat.integerModuloDesc_intCast,
    ModuleCat.hom_nsmul, LinearMap.smul_apply, ModuleCat.integerModuloProjection_apply,
    nsmul_eq_mul] using
      ModuleCat.integerModuloDesc_intCast 3 tripleCast tripleCast_condition x

lemma inclusion_one : inclusion.hom (1 : ZMod 3) = (3 : ZMod 9) := by
  simpa only [Int.cast_one, mul_one] using inclusion_intCast 1

lemma inclusion_one_ne_zero : inclusion.hom (1 : ZMod 3) ≠ 0 := by
  rw [inclusion_one]
  decide

lemma reduction_inclusion : inclusion ≫ reduction = 0 := by
  letI : Epi (ModuleCat.integerModuloProjection 3) :=
    (ModuleCat.epi_iff_surjective _).mpr (ModuleCat.integerModulo_surjective 3)
  apply (cancel_epi (ModuleCat.integerModuloProjection 3)).1
  rw [← Category.assoc, ModuleCat.integerModuloDesc_π]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change reduction.hom (tripleCast.hom x) = 0
  simp only [tripleCast, ModuleCat.hom_nsmul, LinearMap.smul_apply,
    ModuleCat.integerModuloProjection_apply, nsmul_eq_mul]
  change (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))
    ((3 : ZMod 9) * (x : ZMod 9)) = 0
  rw [map_mul, map_ofNat, map_intCast]
  norm_num

/-- The reduction is not monic: its actual coefficient kernel contains three. -/
lemma reduction_not_injective : ¬ Function.Injective reduction.hom := by
  intro h
  have hz : reduction.hom (3 : ZMod 9) = reduction.hom 0 := by
    simpa only [Int.cast_ofNat, map_zero] using reduction_intCast 3
  have : (3 : ZMod 9) = 0 := h hz
  exact (by decide : (3 : ZMod 9) ≠ 0) this

/-- Every three-torsion coefficient is killed by reduction, as an integer divisibility fact. -/
lemma reduction_three_torsion (x : ZMod 9) (hx : (3 : ℕ) • x = 0) : reduction.hom x = 0 := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  have hcast : ((3 * a : ℤ) : ZMod 9) = 0 := by
    simpa only [nsmul_eq_mul, Int.cast_mul, Int.cast_ofNat] using hx
  have hdiv : (9 : ℤ) ∣ 3 * a := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * a) 9).mp hcast
  obtain ⟨b, hb⟩ := hdiv
  have ha : a = 3 * b := by omega
  rw [reduction_intCast, ha, Int.cast_mul, Int.cast_ofNat]
  norm_num

end groupCohomology.CyclicThree
