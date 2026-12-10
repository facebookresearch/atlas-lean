/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Abelian.Ext.PeriodicityNaturality
import MathlibExt.CategoryTheory.Abelian.Ext.SignedDimensionShift
import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveDimensionShift
import MathlibExt.CategoryTheory.Abelian.Ext.SelfExtensionDimensionObstruction
import MathlibExt.Algebra.Homology.DerivedTensor.ScalarPeriodicResolution
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Data.ZMod.Basic

/-!
# A nonflat self-extension with nonzero Yoneda square

The actual module sequence ZMod 2 → ZMod 4 → ZMod 2 uses inclusion by
multiplication by two and reduction modulo two. It is short exact and has
projective middle term. Its injection has no module-linear retraction.

The native extension class is therefore nonzero, and its literal Yoneda
square is nonzero in Ext². Every positive power is nonzero and the endpoint
has infinite projective dimension. The coefficient module is nonflat.

Two actual coefficient maps on a binary biproduct give noncommuting Ext²
routes: the upper map kills the first injected square class and sends the
second to it. No K-flat replacement or higher-product certificate is used.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian CategoryTheory.Abelian.Ext

namespace MathlibExtTest.Ext.ZModFourSelfExtension

private abbrev R := ZMod 4
private abbrev C := ModuleCat.{0} R

private def reduction : R →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
private instance coefficientModule : Module R (ZMod 2) := Module.compHom (ZMod 2) reduction

private abbrev M : C := ModuleCat.of R (ZMod 2)
private abbrev U : C := ModuleCat.of R R
private abbrev V : C := M ⊞ M

private def inclusionValue (m : ZMod 2) : R := 2 * (m.val : R)

private lemma inclusionValue_add : ∀ m n : ZMod 2,
    inclusionValue (m + n) = inclusionValue m + inclusionValue n := by decide

private lemma inclusionValue_smul : ∀ (a : R) (m : ZMod 2),
    inclusionValue (a • m) = a • inclusionValue m := by decide

private lemma inclusionValue_injective : Function.Injective inclusionValue := by decide

private def injection : M ⟶ U := ModuleCat.ofHom
  { toFun := inclusionValue
    map_add' := inclusionValue_add
    map_smul' := inclusionValue_smul }

private def reductionLinearMap : R →ₗ[R] ZMod 2 where
  toFun := reduction
  map_add' := map_add reduction
  map_smul' a x := by
    change reduction (a * x) = reduction a * reduction x
    exact map_mul reduction a x

private def projection : U ⟶ M := ModuleCat.ofHom reductionLinearMap

private lemma sequence_zero : injection ≫ projection = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact (by decide : ∀ m : ZMod 2, reduction (inclusionValue m) = 0)

private def sequence : ShortComplex C := ShortComplex.mk injection projection sequence_zero

private lemma sequence_exact : ∀ x : R, reduction x = 0 →
    ∃ m : ZMod 2, inclusionValue m = x := by decide

private theorem sequence_shortExact : sequence.ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff sequence).mpr sequence_exact
  mono_f := (ModuleCat.mono_iff_injective injection).mpr inclusionValue_injective
  epi_g := (ModuleCat.epi_iff_surjective projection).mpr
    (ZMod.castHom_surjective (by decide : 2 ∣ 4))

private lemma reduction_two : reduction (2 : R) = 0 := by decide

private lemma two_coefficient_zero (m : M) : (2 : R) • m = 0 := by
  change reduction (2 : R) * m = 0
  rw [reduction_two, zero_mul]

private lemma scalar_exact : ∀ x : R, 2 * x = 0 → ∃ y : R, 2 * y = x := by decide

private lemma coefficient_not_flat : ¬ Module.Flat R M :=
  ModuleCat.DerivedTensor.not_flat_of_scalar_periodic (2 : R) scalar_exact M two_coefficient_zero

private lemma injection_one : injection.hom (1 : M) = (2 : R) := by decide

private lemma no_retraction : ¬ ∃ r : U ⟶ M, injection ≫ r = 𝟙 M := by
  rintro ⟨r, hr⟩
  have hvalue := ConcreteCategory.congr_hom hr (1 : M)
  change r.hom (injection.hom (1 : M)) = (1 : M) at hvalue
  rw [injection_one] at hvalue
  have hzero : r.hom (2 : R) = 0 := by
    calc
      r.hom (2 : R) = r.hom ((2 : R) • (1 : R)) := by rw [smul_eq_mul, mul_one]
      _ = (2 : R) • r.hom (1 : R) := r.hom.map_smul (2 : R) (1 : R)
      _ = 0 := two_coefficient_zero _
  exact (by decide : (1 : ZMod 2) ≠ 0) (hvalue.symm.trans hzero)

private def extensionClass : Ext M M 1 := sequence_shortExact.extClass
private def squareClass : Ext M M 2 := selfExtensionPower sequence_shortExact 2

private lemma extensionClass_ne_zero : extensionClass ≠ 0 :=
  extClass_ne_zero_of_no_retraction sequence_shortExact no_retraction

private lemma squareClass_value : squareClass = extensionClass.comp extensionClass rfl :=
  selfExtensionPower_two sequence_shortExact

private lemma squareClass_ne_zero : squareClass ≠ 0 :=
  selfExtensionPower_ne_zero sequence_shortExact no_retraction 1

private def firstClass : Ext M V 2 := squareClass.comp (Ext.mk₀ biprod.inl) (add_zero 2)
private def secondClass : Ext M V 2 := squareClass.comp (Ext.mk₀ biprod.inr) (add_zero 2)

private lemma firstClass_detector : firstClass.comp (Ext.mk₀ biprod.fst) (add_zero 2) =
    squareClass := by
  simp only [firstClass, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    biprod.inl_fst, Ext.comp_mk₀_id]

private lemma secondClass_detector : secondClass.comp (Ext.mk₀ biprod.snd) (add_zero 2) =
    squareClass := by
  simp only [secondClass, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    biprod.inr_snd, Ext.comp_mk₀_id]

private lemma firstClass_ne_zero : firstClass ≠ 0 := by
  intro h
  have hdet := congrArg (fun x : Ext M V 2 => x.comp (Ext.mk₀ biprod.fst) (add_zero 2)) h
  rw [firstClass_detector, Ext.zero_comp] at hdet
  exact squareClass_ne_zero hdet

private def upper : V ⟶ V := biprod.snd ≫ biprod.inl
private def lower : V ⟶ V := biprod.fst ≫ biprod.inr

private lemma upper_first : firstClass.comp (Ext.mk₀ upper) (add_zero 2) = 0 := by
  simp only [firstClass, upper, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    Category.assoc, biprod.inl_snd, Category.zero_comp, Ext.mk₀_zero, Ext.comp_zero]

private lemma upper_second : secondClass.comp (Ext.mk₀ upper) (add_zero 2) = firstClass := by
  simp only [secondClass, firstClass, upper, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, Category.assoc, biprod.inr_snd, Category.id_comp]

private lemma lower_first : firstClass.comp (Ext.mk₀ lower) (add_zero 2) = secondClass := by
  simp only [firstClass, secondClass, lower, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, Category.assoc, biprod.inl_fst, Category.id_comp]

private lemma lower_second : secondClass.comp (Ext.mk₀ lower) (add_zero 2) = 0 := by
  simp only [secondClass, lower, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    Category.assoc, biprod.inr_fst, Category.zero_comp, Ext.mk₀_zero, Ext.comp_zero]

private lemma upper_lower_first : firstClass.comp (Ext.mk₀ (upper ≫ lower)) (add_zero 2) = 0 := by
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, upper_first, Ext.zero_comp]

private lemma lower_upper_first : firstClass.comp (Ext.mk₀ (lower ≫ upper)) (add_zero 2) =
    firstClass := by
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, lower_first, upper_second]

private lemma upper_nonzero : upper ≠ 0 := by
  intro h
  have hz := upper_second
  rw [h, Ext.mk₀_zero, Ext.comp_zero] at hz
  exact firstClass_ne_zero hz.symm

private lemma coefficient_routes_distinct :
    (extFunctorObj M 2).map (upper ≫ lower) ≠ (extFunctorObj M 2).map (lower ≫ upper) := by
  intro h
  have hvalue := ConcreteCategory.congr_hom h firstClass
  change firstClass.comp (Ext.mk₀ (upper ≫ lower)) (add_zero 2) =
    firstClass.comp (Ext.mk₀ (lower ≫ upper)) (add_zero 2) at hvalue
  rw [upper_lower_first, lower_upper_first] at hvalue
  exact firstClass_ne_zero hvalue.symm

example : sequence.ShortExact := sequence_shortExact

example : ¬ ∃ r : U ⟶ M, injection ≫ r = 𝟙 M := no_retraction

example : ¬ Module.Flat R M := coefficient_not_flat

example : extensionClass ≠ 0 ∧ squareClass ≠ 0 := ⟨extensionClass_ne_zero, squareClass_ne_zero⟩

example : squareClass = extensionClass.comp extensionClass rfl := squareClass_value

example : Ext.δ sequence_shortExact 1 2 rfl extensionClass = squareClass := by
  rw [standardBoundary_one_two]
  exact squareClass_value.symm

example (n : ℕ) : selfExtensionPower sequence_shortExact (n + 1) ≠ 0 :=
  selfExtensionPower_ne_zero sequence_shortExact no_retraction n

example (Y : C) : Ext M Y 1 ≃+ Ext M Y 2 := yonedaDimensionShiftEquiv sequence_shortExact Y 0

example (Y : C) : Ext M Y 3 ≃+ Ext M Y 6 := selfPeriodicityEquiv sequence_shortExact Y 2 3

example : projectiveDimension M = ⊤ :=
  projectiveDimension_eq_top_of_nonsplit_selfExtension sequence_shortExact no_retraction

example : firstClass ≠ 0 ∧ firstClass.comp (Ext.mk₀ biprod.fst) (add_zero 2) = squareClass :=
  ⟨firstClass_ne_zero, firstClass_detector⟩

example : upper ≠ 0 ∧ firstClass.comp (Ext.mk₀ upper) (add_zero 2) = 0 :=
  ⟨upper_nonzero, upper_first⟩

example : secondClass.comp (Ext.mk₀ upper) (add_zero 2) = firstClass := upper_second

example : (extFunctorObj M 2).map (upper ≫ lower) ≠
    (extFunctorObj M 2).map (lower ≫ upper) := coefficient_routes_distinct

end MathlibExtTest.Ext.ZModFourSelfExtension
