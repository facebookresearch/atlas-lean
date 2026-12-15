/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicProjectiveDimension
public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicSourceNaturality
public import MathlibExtTest.Algebra.Homology.ZModFourPeriodicExtTests
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Higher Yoneda products of the original integer-modulo-four classes

The new general rank-one APIs use the published original resolution and
term maps. Alternating integer signs act trivially on its two-element
residue. Actual powers of the same Yoneda unit are therefore the original
class-one representatives, and their products give the full higher
coefficient multiplication law. The original coefficient inclusion and
quotient provide genuine failures of higher Ext to preserve injectivity
and surjectivity.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ProjectiveResolution
open MathlibExtTest.ZModFourPeriodic

namespace MathlibExtTest.ZModFourHigherYoneda

attribute [local instance] MathlibExtTest.ZModFourPeriodic.nativeHasExt

abbrev P : ProjectiveResolution residue := resolution

theorem scalarMap_eq_double : RankOnePeriodic.scalarMap (2 : R) = double := by
  ext r
  rfl

/-- The new general input is earned from the original published differential maps. -/
theorem differential_chart (n : ℕ) : P.complex.d (n + 1) n ≫ (termIso n).hom =
    (termIso (n + 1)).hom ≫ RankOnePeriodic.scalarMap (2 : R) := by
  rw [scalarMap_eq_double]
  by_cases h : Even n
  · have h' : ¬ Even (n + 1) := by simpa only [Nat.even_add_one, not_not] using h
    simpa only [termIso, dif_pos h, dif_neg h'] using data.complex_d_even n h
  · have h' : Even (n + 1) := by simpa only [Nat.even_add_one] using h
    simpa only [termIso, dif_neg h, dif_pos h'] using data.complex_d_odd n h

/-- The general quotient reader is the unchanged original reduction. -/
theorem original_quotient : RankOnePeriodic.quotient P termIso = quotient := by
  have h₀ : termIso 0 = data.termIsoZero := by
    simp only [termIso, dif_pos (show Even 0 by decide)]
  simp only [RankOnePeriodic.quotient, resolution_π_zero, h₀,
    Category.assoc, Iso.inv_hom_id_assoc]

theorem original_unit_value : RankOnePeriodic.quotient P termIso (1 : R) = (1 : k) := by
  rw [original_quotient, quotient_apply, reduction_one]

theorem residue_scalar_two (x : k) : (2 : R) • x = 0 := by
  change reduction (2 : R) * x = 0
  rw [reduction_two, zero_mul]

/-- The general free-term map agrees with the original coefficient representative. -/
theorem original_freeMap (x : k) : RankOnePeriodic.freeMap residue x = representative x := by
  ext r
  change reduction r * x = x * reduction r
  exact mul_comm _ _

theorem original_positiveClass (n : ℕ) (x : k) :
    RankOnePeriodic.positiveClass P (2 : R) termIso differential_chart residue n
      ⟨x, residue_scalar_two x⟩ = positiveClass n x := by
  rw [RankOnePeriodic.positiveClass, positiveClass, original_freeMap]

/-- The higher unit is exactly the original native class-one representative. -/
abbrev actualUnit : Ext.{0} residue residue 1 :=
  RankOnePeriodic.yonedaUnit P (2 : R) termIso differential_chart

theorem actualUnit_original : actualUnit = positiveClass 0 1 := by
  rw [actualUnit, RankOnePeriodic.yonedaUnit_eq_positiveClass]
  have h : (⟨RankOnePeriodic.quotient P termIso (1 : R),
      RankOnePeriodic.scalar_quotient_zero P (2 : R) termIso differential_chart
        (RankOnePeriodic.quotient P termIso (1 : R))⟩ :
      RankOnePeriodic.cycles (2 : R) residue) = ⟨(1 : k), residue_scalar_two 1⟩ := by
    apply Subtype.ext
    exact original_unit_value
  rw [h]
  exact original_positiveClass 0 1

/-- Native Yoneda powers, using the actual original resolution and generator. -/
abbrev actualPower (n : ℕ) : Ext.{0} residue residue n :=
  RankOnePeriodic.yonedaPower P (2 : R) termIso differential_chart n

theorem sign_smul (n : ℕ) (x : k) : (n : ℤ).negOnePow • x = x := by
  induction n with
  | zero => simp only [Int.negOnePow_zero, one_smul]
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, Int.negOnePow_succ,
      Units.neg_smul, ih]
    exact (by decide : ∀ x : k, -x = x) x

theorem powerPhase_smul (n : ℕ) (x : k) : RankOnePeriodic.powerPhase n • x = x := by
  induction n with
  | zero => simp only [RankOnePeriodic.powerPhase_zero, one_smul]
  | succ n ih => rw [RankOnePeriodic.powerPhase_succ, mul_smul, ih, sign_smul]

/-- Every actual positive power is the published original unit representative. -/
theorem actualPower_succ_original (n : ℕ) : actualPower (n + 1) = positiveClass n 1 := by
  rw [actualPower, RankOnePeriodic.yonedaPower_positiveClass]
  have h : (RankOnePeriodic.powerPhase (n + 1) •
      RankOnePeriodic.quotientCycle P (2 : R) termIso differential_chart) =
      (⟨(1 : k), residue_scalar_two 1⟩ : RankOnePeriodic.cycles (2 : R) residue) := by
    apply Subtype.ext
    simp only [RankOnePeriodic.cycles_units_smul_val, RankOnePeriodic.quotientCycle,
      original_unit_value, powerPhase_smul]
  rw [h]
  exact original_positiveClass n 1

/-- All degrees retain the original classes, including the native degree-zero identity. -/
theorem actualPower_original (n : ℕ) : actualPower n = allDegreeClass n 1 := by
  cases n with
  | zero => simp only [actualPower, RankOnePeriodic.yonedaPower_zero, allDegreeClass,
      coefficient_one]
  | succ n => exact actualPower_succ_original n

theorem original_unit_product (n m t : ℕ) (h : n + m = t) :
    (allDegreeClass n 1).comp (allDegreeClass m 1) h = allDegreeClass t 1 := by
  rw [← actualPower_original n, ← actualPower_original m, ← actualPower_original t]
  exact RankOnePeriodic.yonedaPower_comp P (2 : R) termIso differential_chart n m t h

theorem allDegreeClass_zero (n : ℕ) : allDegreeClass n 0 = 0 := by
  cases n with
  | zero => simp only [allDegreeClass, coefficient_zero, Ext.mk₀_zero]
  | succ n => exact positiveClass_zero n

/-- The full higher product is the original residue coefficient product. -/
theorem original_coefficient_product (n m t : ℕ) (h : n + m = t) (x y : k) :
    (allDegreeClass n x).comp (allDegreeClass m y) h = allDegreeClass t (x * y) := by
  fin_cases x <;> fin_cases y
  · simp only [allDegreeClass_zero, zero_mul, Ext.zero_comp]
  · simp only [allDegreeClass_zero, zero_mul, Ext.zero_comp]
  · simp only [allDegreeClass_zero, mul_zero, Ext.comp_zero]
  · simpa only [one_mul] using original_unit_product n m t h

/-- Nonvanishing is earned for these actual powers, with no supplied Ext outcome. -/
theorem actualPower_ne_zero (n : ℕ) : actualPower n ≠ 0 :=
  RankOnePeriodic.yonedaPower_ne_zero P (2 : R) termIso differential_chart n

/-- The original residue module has infinite native projective dimension. -/
theorem residue_projectiveDimension_top : projectiveDimension residue = ⊤ :=
  RankOnePeriodic.projectiveDimension_eq_top P (2 : R) termIso differential_chart

/-- The original coefficient inclusion kills the nonzero original positive class. -/
theorem injection_kills_class (n : ℕ) :
    (positiveClass n 1).comp (Ext.mk₀ injection) (add_zero (n + 1)) = 0 :=
  RankOnePeriodic.ext_regular_eq_zero P (2 : R) termIso differential_chart n _

theorem injection_not_injective_on_ext (n : ℕ) :
    ¬ Function.Injective ((Ext.mk₀ injection).postcomp residue (add_zero (n + 1))) := by
  intro h
  apply positiveClass_one_ne_zero n
  apply h
  change (positiveClass n 1).comp (Ext.mk₀ injection) (add_zero (n + 1)) =
    (0 : Ext.{0} residue residue (n + 1)).comp (Ext.mk₀ injection) (add_zero (n + 1))
  rw [injection_kills_class, Ext.zero_comp]

/-- The original epimorphic coefficient quotient is not surjective on positive Ext. -/
theorem quotient_not_surjective_on_ext (n : ℕ) :
    ¬ Function.Surjective ((Ext.mk₀ quotient).postcomp residue (add_zero (n + 1))) := by
  intro h
  obtain ⟨α, hα⟩ := h (positiveClass n 1)
  have h₀ : α = 0 :=
    RankOnePeriodic.ext_regular_eq_zero P (2 : R) termIso differential_chart n α
  rw [h₀, Ext.zero_comp] at hα
  exact positiveClass_one_ne_zero n hα.symm

theorem scalarMap_eq_scale (c : R) : RankOnePeriodic.scalarMap c = scale c := by
  ext r
  rfl

/-- Actual scalar resolution maps retain the higher generator powers through native naturality. -/
theorem original_source_naturality (c : R) (n : ℕ) :
    (actualPower n).comp (Ext.mk₀ (coefficient (reduction c))) (add_zero n) =
      (Ext.mk₀ (coefficient (reduction c))).comp (actualPower n) (zero_add n) := by
  apply RankOnePeriodic.yonedaPower_source_naturality P P (2 : R) (2 : R)
    termIso termIso differential_chart differential_chart (resolutionHom c) c
  · simpa only [scalarMap_eq_scale] using resolutionHom_component c 0
  · simpa only [scalarMap_eq_scale] using resolutionHom_component c 1

/-- The original quotient has no module-linear section, by its actual multiplication-by-two law. -/
theorem quotient_no_section : ¬ ∃ s : residue ⟶ regular, s ≫ quotient = 𝟙 residue := by
  rintro ⟨s, hs⟩
  have h₂ : (2 : R) * s (1 : k) = 0 := by
    have h := s.hom.map_smul (2 : R) (1 : k)
    change s (reduction (2 : R) * (1 : k)) = (2 : R) * s (1 : k) at h
    rw [reduction_two, zero_mul, s.hom.map_zero] at h
    exact h.symm
  have hq := ConcreteCategory.congr_hom hs (1 : k)
  change reduction (s (1 : k)) = (1 : k) at hq
  exact (by decide : ∀ r : R, (2 : R) * r = 0 → reduction r ≠ (1 : k))
    (s (1 : k)) h₂ hq

/-- The original ideal inclusion and reduction give the actual nonsplit residue extension. -/
def modFourSequence : ShortComplex (ModuleCat R) :=
  ShortComplex.mk injection quotient (by
    ext x
    change reduction (idealLift x) = 0
    exact (by decide : ∀ x : k, reduction (idealLift x) = 0) x)

theorem modFourSequence_shortExact : modFourSequence.ShortExact := by
  refine ⟨?_, by infer_instance, by infer_instance⟩
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ r : R, reduction r = 0 → ∃ x : k, idealLift x = r
  decide

/-- Native exactness proves the canonical extension class nonzero from the original
absent section. -/
theorem modFour_extClass_ne_zero : modFourSequence_shortExact.extClass ≠ 0 := by
  intro h
  have hx : (Ext.mk₀ (𝟙 residue)).comp modFourSequence_shortExact.extClass rfl = 0 := by
    rw [Ext.mk₀_id_comp, h]
  obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₃ (X := residue)
    (hS := modFourSequence_shortExact) (n₀ := 0) (n₁ := 1) (Ext.mk₀ (𝟙 residue)) rfl hx
  let s : residue ⟶ regular := Ext.addEquiv₀ β
  have hs : Ext.mk₀ s = β := Ext.mk₀_addEquiv₀_apply β
  rw [← hs, Ext.mk₀_comp_mk₀] at hβ
  have hz : Ext.mk₀ (s ≫ quotient - 𝟙 residue) = 0 := by
    simpa only [sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg] using sub_eq_zero.mpr hβ
  have hsection : s ≫ quotient = 𝟙 residue :=
    sub_eq_zero.mp ((Ext.mk₀_eq_zero_iff _).1 hz)
  exact quotient_no_section ⟨s, hsection⟩

/-- The actual canonical nonsplit extension has the original native class-one representative. -/
theorem modFour_extClass_original : modFourSequence_shortExact.extClass = positiveClass 0 1 := by
  obtain ⟨x, hx⟩ := positiveClass_surjective 0 modFourSequence_shortExact.extClass
  have h₀ : x ≠ 0 := by
    intro h
    apply modFour_extClass_ne_zero
    rw [← hx, h, positiveClass_zero]
  have h₁ : x = 1 := (by decide : ∀ x : k, x ≠ 0 → x = 1) x h₀
  rw [← hx, h₁]

theorem modFour_extClass_actualUnit : modFourSequence_shortExact.extClass = actualUnit := by
  rw [modFour_extClass_original, actualUnit_original]

theorem positiveClass_sign_smul (m n : ℕ) (x : k) :
    (m : ℤ).negOnePow • positiveClass n x = positiveClass n x := by
  simpa only [Units.smul_def, map_zsmul] using
    congrArg (positiveClassMap n : k → Ext.{0} residue residue (n + 1)) (sign_smul m x)

theorem actualPower_sign_smul (m n : ℕ) :
    (m : ℤ).negOnePow • actualPower (n + 1) = actualPower (n + 1) := by
  rw [actualPower_succ_original]
  exact positiveClass_sign_smul m n 1

/-- The native signed connecting map advances the actual original unit power. -/
theorem modFour_connecting_power (n : ℕ) :
    Ext.δ modFourSequence_shortExact n (n + 1) rfl (actualPower n) = actualPower (n + 1) := by
  change (n + 1 : ℤ).negOnePow •
    modFourSequence_shortExact.extClass.comp (actualPower n) (by omega) = _
  rw [modFour_extClass_actualUnit]
  change (n + 1 : ℤ).negOnePow •
    (RankOnePeriodic.yonedaUnit P (2 : R) termIso differential_chart).comp
      (RankOnePeriodic.yonedaPower P (2 : R) termIso differential_chart n) (by omega) = _
  rw [← RankOnePeriodic.yonedaPower_succ]
  exact actualPower_sign_smul (n + 1) n

example : (positiveClass 0 1).comp (positiveClass 0 1) rfl = positiveClass 1 1 :=
  original_unit_product 1 1 2 rfl
example : (positiveClass 1 1).comp (positiveClass 2 1) rfl = positiveClass 4 1 :=
  original_unit_product 2 3 5 rfl
example : actualPower 7 ≠ 0 := actualPower_ne_zero 7
example : projectiveDimension residue = ⊤ := residue_projectiveDimension_top
example (n : ℕ) : ¬ Function.Injective
    ((Ext.mk₀ injection).postcomp residue (add_zero (n + 1))) := injection_not_injective_on_ext n
example (n : ℕ) : ¬ Function.Surjective
    ((Ext.mk₀ quotient).postcomp residue (add_zero (n + 1))) := quotient_not_surjective_on_ext n
example : modFourSequence_shortExact.extClass ≠ 0 := modFour_extClass_ne_zero
example : modFourSequence_shortExact.extClass.comp modFourSequence_shortExact.extClass rfl =
    positiveClass 1 1 := by rw [modFour_extClass_original]; exact original_unit_product 1 1 2 rfl
example : Ext.δ modFourSequence_shortExact 4 5 rfl (actualPower 4) = actualPower 5 :=
  modFour_connecting_power 4

end MathlibExtTest.ZModFourHigherYoneda
