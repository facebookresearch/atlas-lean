/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of the injective-resolution augmentation proof are adapted from:

Mathlib/CategoryTheory/Abelian/Injective/Resolution.lean (Mathlib).
Revision: fc4f59e577feb1a4956671bc04ac18aaaf8cd842
https://github.com/leanprover-community/mathlib4
Copyright (c) 2022 Jujian Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jujian Zhang, Kim Morrison
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
import MathlibExt.CategoryTheory.Abelian.Ext.AugmentedInjectiveResolutionValues
import MathlibExt.Algebra.Homology.HomologicalComplex.ConeBoundary
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Positive Ext representatives and concrete coefficient maps

The actual injective resolution `ℤ → ℚ → ℚ/ℤ` supplies a degree-one cocycle
from `ℤ/5` with value `1/5`. No map from `ℤ/5` to `ℚ` is nonzero, so this
cocycle survives the incoming-boundary quotient. Doubling the coefficients
sends it to the independently specified cocycle with value `2/5`.

The degree-zero coefficient cases use the actual chosen injective resolution
of `ℤ/6`. Their raw representatives send `1` to `1`, `2` and `4` before the
derived comparison is applied. The final cases evaluate the extension of a
split diagram at a degree in the image of its shape embedding.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject
open CategoryTheory.DerivedCoyoneda

namespace MathlibExtTest.PositiveCoefficientResolutionValue

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev Q : C := ModuleCat.of ℤ ℚ
private abbrev QZ : C := ModuleCat.of ℤ (AddCircle (1 : ℚ))
private abbrev Z5 : C := ModuleCat.of ℤ (ZMod 5)
private abbrev Z6 : C := ModuleCat.of ℤ (ZMod 6)

private instance : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩

private instance rationalInjective : Injective Q :=
  Module.injective_object_of_injective_module ℤ ℚ
    (inj := (Module.Baer.of_divisible ℚ).injective)

private instance rationalCircleInjective : Injective QZ :=
  Module.injective_object_of_injective_module ℤ (AddCircle (1 : ℚ))
    (inj := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).injective)

private abbrev integerInclusion : Z ⟶ Q :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ 1)

private abbrev rationalQuotient : Q ⟶ QZ :=
  ModuleCat.ofHom
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap

private theorem rationalSequence_exact : Function.Exact integerInclusion rationalQuotient := by
  intro q
  change ((q : AddCircle (1 : ℚ)) = 0) ↔ ∃ n : ℤ, n • (1 : ℚ) = q
  exact AddCircle.coe_eq_zero_iff (1 : ℚ)

private theorem rationalSequence_comp : integerInclusion ≫ rationalQuotient = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro n
  change rationalQuotient.hom (integerInclusion.hom n) = 0
  exact rationalSequence_exact.apply_apply_eq_zero n

private instance integerInclusion_mono : Mono integerInclusion :=
  (ModuleCat.mono_iff_injective _).mpr (by
    intro x y h
    have h' : (x : ℚ) = (y : ℚ) := by
      change (LinearMap.toSpanSingleton ℤ ℚ 1) x =
        (LinearMap.toSpanSingleton ℤ ℚ 1) y at h
      simpa only [LinearMap.toSpanSingleton_apply, zsmul_eq_mul, mul_one] using h
    exact_mod_cast h')

private instance rationalQuotient_epi : Epi rationalQuotient :=
  (ModuleCat.epi_iff_surjective _).mpr
    (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)))

private abbrev rationalSequence : ShortComplex C :=
  ShortComplex.mk integerInclusion rationalQuotient rationalSequence_comp

private theorem rationalSequence_shortExact : rationalSequence.ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    rationalSequence_exact

private def resolutionTerm : ℕ → C
  | 0 => Q
  | 1 => QZ
  | _ + 2 => 0

private def resolutionDifferential : ∀ n, resolutionTerm n ⟶ resolutionTerm (n + 1)
  | 0 => rationalQuotient
  | _ + 1 => 0

private def rationalCocomplex : CochainComplex C ℕ :=
  CochainComplex.of resolutionTerm resolutionDifferential (by
    intro n
    cases n with
    | zero =>
      change rationalQuotient ≫ (0 : QZ ⟶ (0 : C)) = 0
      exact comp_zero
    | succ n =>
      change (0 : resolutionTerm (n + 1) ⟶ resolutionTerm (n + 2)) ≫
        (0 : resolutionTerm (n + 2) ⟶ resolutionTerm (n + 3)) = 0
      exact zero_comp)

private theorem rationalCocomplex_d_zero_one : rationalCocomplex.d 0 1 = rationalQuotient := by
  rfl

private theorem rationalCocomplex_exact_succ (n : ℕ) :
    rationalCocomplex.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
  cases n with
  | zero =>
      change (ShortComplex.mk rationalQuotient (0 : QZ ⟶ (0 : C)) _).Exact
      exact (ShortComplex.exact_iff_epi _ rfl).mpr inferInstance
  | succ n =>
      apply ShortComplex.exact_of_isZero_X₂
      change IsZero (0 : C)
      exact isZero_zero C

private def rationalAugmentation : (CochainComplex.single₀ C).obj Z ⟶ rationalCocomplex :=
  (CochainComplex.fromSingle₀Equiv rationalCocomplex Z).symm
    ⟨integerInclusion, by rw [rationalCocomplex_d_zero_one]; exact rationalSequence_comp⟩

private def rationalResolution : InjectiveResolution Z where
  cocomplex := rationalCocomplex
  injective n := by
    rcases n with _ | _ | n
    · change Injective Q
      infer_instance
    · change Injective QZ
      infer_instance
    · change Injective (0 : C)
      infer_instance
  ι := rationalAugmentation
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
        rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
        · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).mpr
            ⟨rationalSequence_shortExact.exact, inferInstance⟩
          refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
          · have haug : rationalAugmentation.f 0 = integerInclusion :=
              CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
            change 𝟙 _ ≫ integerInclusion = rationalAugmentation.f 0 ≫ 𝟙 _
            exact (Category.id_comp integerInclusion).trans
              (haug.symm.trans (Category.comp_id _).symm)
          · change 𝟙 _ ≫ rationalQuotient = rationalCocomplex.d 0 1 ≫ 𝟙 _
            exact (Category.id_comp rationalQuotient).trans
              (rationalCocomplex_d_zero_one.symm.trans (Category.comp_id _).symm)
        all_goals rfl
    | succ n =>
        rw [quasiIsoAt_iff_exactAt]
        · exact rationalCocomplex_exact_succ n
        · exact CochainComplex.exactAt_succ_single_obj Z n⟩

private abbrev fifthCharacter : ZMod 5 →+ AddCircle (1 : ℚ) :=
  ZMod.lift 5 ⟨CharacterModule.int.divByNat 5, CharacterModule.int.divByNat_self 5⟩

private abbrev fifth : Z5 ⟶ QZ := ModuleCat.ofHom fifthCharacter.toIntLinearMap
private abbrev twoFifths : Z5 ⟶ QZ := fifth + fifth

private theorem fifth_value : fifth.hom (1 : ZMod 5) = ((1 / 5 : ℚ) : AddCircle (1 : ℚ)) := by
  change fifthCharacter (1 : ZMod 5) = ((1 / 5 : ℚ) : AddCircle (1 : ℚ))
  have hlift : fifthCharacter (1 : ZMod 5) = CharacterModule.int.divByNat 5 (1 : ℤ) := by
    let p : {g : ℤ →+ AddCircle (1 : ℚ) // g (5 : ℤ) = 0} :=
      ⟨CharacterModule.int.divByNat 5, CharacterModule.int.divByNat_self 5⟩
    change (ZMod.lift 5 p) ((1 : ℤ) : ZMod 5) = p.val (1 : ℤ)
    exact ZMod.lift_coe 5 p 1
  have hvalue : CharacterModule.int.divByNat 5 (1 : ℤ) =
      ((1 / 5 : ℚ) : AddCircle (1 : ℚ)) := by
    dsimp only [CharacterModule.int.divByNat]
    change (LinearMap.toSpanSingleton ℤ (AddCircle (1 : ℚ))
      (((5 : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ))) 1 = _
    simpa only [one_div] using
      LinearMap.toSpanSingleton_apply_one ℤ (AddCircle (1 : ℚ))
        (((5 : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ))
  exact hlift.trans hvalue

private theorem twoFifths_value :
    twoFifths.hom (1 : ZMod 5) = ((2 / 5 : ℚ) : AddCircle (1 : ℚ)) := by
  change fifth.hom (1 : ZMod 5) + fifth.hom (1 : ZMod 5) = _
  rw [fifth_value, ← AddCircle.coe_add]
  norm_num

private theorem fifth_ne_zero : fifth ≠ 0 := by
  intro h
  have hz := ConcreteCategory.congr_hom h (1 : ZMod 5)
  change fifth.hom (1 : ZMod 5) = 0 at hz
  rw [fifth_value, AddCircle.coe_eq_zero_iff] at hz
  obtain ⟨n, hn⟩ := hz
  have hden := congrArg Rat.den hn
  simp only [zsmul_one, Rat.den_intCast] at hden
  norm_num at hden

private theorem hom_five_to_rationals_eq_zero (f : Z5 ⟶ Q) : f = 0 := by
  have h5 : (5 : ℕ) • f.hom (1 : ZMod 5) = 0 := by
    rw [← map_nsmul]
    rw [show (5 : ℕ) • (1 : ZMod 5) = 0 by decide, map_zero]
  have h5' : (5 : ℚ) * f.hom (1 : ZMod 5) = 0 := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using h5
  have h1 : f.hom (1 : ZMod 5) = 0 :=
    (mul_eq_zero.mp h5').resolve_left (by norm_num)
  apply ModuleCat.hom_ext
  ext a
  change f.hom a = 0
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (n := 5) a
  rw [← hn]
  have hmap : f.hom (n : ZMod 5) = n • f.hom (1 : ZMod 5) := by
    simpa only [zsmul_one] using map_zsmul f.hom n (1 : ZMod 5)
  rw [hmap, h1, zsmul_zero]

private theorem fifth_cycle : fifth ≫ rationalResolution.cocomplex.d 1 2 = 0 := by
  change fifth ≫ (0 : QZ ⟶ (0 : C)) = 0
  exact comp_zero

private theorem twoFifths_cycle : twoFifths ≫ rationalResolution.cocomplex.d 1 2 = 0 := by
  change twoFifths ≫ (0 : QZ ⟶ (0 : C)) = 0
  exact comp_zero

private abbrev fifthExt : Abelian.Ext Z5 Z 1 :=
  rationalResolution.extMk fifth 2 rfl fifth_cycle

private abbrev twoFifthsExt : Abelian.Ext Z5 Z 1 :=
  rationalResolution.extMk twoFifths 2 rfl twoFifths_cycle

private theorem extOne_zero_has_boundary {X Y : C} (I : InjectiveResolution Y)
    (f : X ⟶ I.cocomplex.X 1) (hf : f ≫ I.cocomplex.d 1 2 = 0)
    (h : I.extMk f 2 rfl hf = 0) :
    ∃ g : X ⟶ I.cocomplex.X 0, g ≫ I.cocomplex.d 0 1 = f :=
  (I.extMk_eq_zero_iff f 2 rfl hf 0 rfl).mp h

private theorem extMk_congr_hom {X Y : C} (I : InjectiveResolution Y) (n : ℕ)
    (f g : X ⟶ I.cocomplex.X n) (hf : f ≫ I.cocomplex.d n (n + 1) = 0)
    (hg : g ≫ I.cocomplex.d n (n + 1) = 0) (h : f = g) :
    I.extMk f (n + 1) rfl hf = I.extMk g (n + 1) rfl hg := by
  cases h
  rfl

private theorem fifthExt_ne_zero : fifthExt ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ := extOne_zero_has_boundary rationalResolution fifth fifth_cycle h
  have hg0 : g = 0 := hom_five_to_rationals_eq_zero g
  rw [hg0, zero_comp] at hg
  exact fifth_ne_zero hg.symm

private abbrev doubleIntegers : Z ⟶ Z := 𝟙 Z + 𝟙 Z

private def doubleRationalResolution : InjectiveResolution.Hom
    rationalResolution rationalResolution doubleIntegers where
  hom := 𝟙 rationalResolution.cocomplex + 𝟙 rationalResolution.cocomplex
  ι_f_zero_comp_hom_f_zero := by
    have hcoeff : ((CochainComplex.single₀ C).map doubleIntegers).f 0 =
        𝟙 (((CochainComplex.single₀ C).obj Z).X 0) +
          𝟙 (((CochainComplex.single₀ C).obj Z).X 0) := by
      dsimp only [doubleIntegers]
      rw [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_id,
        HomologicalComplex.add_f_apply, HomologicalComplex.id_f]
    rw [hcoeff, HomologicalComplex.add_f_apply, HomologicalComplex.id_f]
    simp only [Preadditive.comp_add, Preadditive.add_comp,
      Category.comp_id, Category.id_comp]

private theorem fifth_postcomp_double :
    fifth ≫ doubleRationalResolution.hom.f 1 = twoFifths := by
  change fifth ≫ (𝟙 QZ + 𝟙 QZ) = fifth + fifth
  rw [Preadditive.comp_add, Category.comp_id]

private theorem fifthExt_coefficient :
    (Abelian.extFunctorObj Z5 1).map doubleIntegers fifthExt = twoFifthsExt := by
  change fifthExt.comp (Abelian.Ext.mk₀ doubleIntegers) (add_zero 1) = _
  have h := rationalResolution.extMk_comp_mk₀ fifth 2 rfl fifth_cycle doubleRationalResolution
  exact h.trans (extMk_congr_hom rationalResolution 1
    (fifth ≫ doubleRationalResolution.hom.f 1) twoFifths
    ((congrArg (fun m => m ≫ rationalResolution.cocomplex.d 1 2)
      fifth_postcomp_double).trans twoFifths_cycle) twoFifths_cycle fifth_postcomp_double)

/-- The seed uses the actual cycle and native homology projection before the comparison. -/
private def derivedSeed (X : C) {Y : C} (I : InjectiveResolution Y) (n : ℕ)
    (f : X ⟶ I.cocomplex.X n) (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    ((preadditiveCoyoneda.obj (Opposite.op X)).rightDerived n).obj Y :=
  let hE := homologyDataExt X I n
  let c : hE.K := ⟨f, hf⟩
  (I.isoRightDerivedObj (preadditiveCoyoneda.obj (Opposite.op X)) n).inv
    (((mappedCocomplex X I).sc n).homologyπ (hE.cyclesIso.inv c))

private theorem comparison_derivedSeed (X : C) {Y : C} (I : InjectiveResolution Y) (n : ℕ)
    (f : X ⟶ I.cocomplex.X n) (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    rightDerivedCoyonedaObjAddEquiv X I n (derivedSeed X I n f hf) =
      I.extMk f (n + 1) rfl hf := by
  let hE := homologyDataExt X I n
  let c : hE.K := ⟨f, hf⟩
  let hI := I.isoRightDerivedObj (preadditiveCoyoneda.obj (Opposite.op X)) n
  let a := ((mappedCocomplex X I).sc n).homologyπ (hE.cyclesIso.inv c)
  have hIa := ConcreteCategory.congr_hom hI.inv_hom_id a
  change hI.hom (hI.inv a) = a at hIa
  change hE.homologyIso.hom (hI.hom (hI.inv a)) = _
  rw [hIa]
  have hπ := ConcreteCategory.congr_hom hE.homologyπ_comp_homologyIso_hom
    (hE.cyclesIso.inv c)
  change hE.homologyIso.hom a = hE.π (hE.cyclesIso.hom (hE.cyclesIso.inv c)) at hπ
  have hc := ConcreteCategory.congr_hom hE.cyclesIso.inv_hom_id c
  change hE.cyclesIso.hom (hE.cyclesIso.inv c) = c at hc
  rw [hc] at hπ
  exact hπ

private abbrev positiveDerivedSeed := derivedSeed Z5 rationalResolution 1 fifth fifth_cycle

example : fifth.hom (1 : ZMod 5) = ((1 / 5 : ℚ) : AddCircle (1 : ℚ)) := fifth_value

example : fifthExt ≠ 0 := fifthExt_ne_zero

example : rightDerivedCoyonedaObjAddEquiv Z5 rationalResolution 1 positiveDerivedSeed =
    fifthExt := comparison_derivedSeed Z5 rationalResolution 1 fifth fifth_cycle

example : positiveDerivedSeed ≠ 0 := by
  intro h
  have hc := comparison_derivedSeed Z5 rationalResolution 1 fifth fifth_cycle
  change rightDerivedCoyonedaObjAddEquiv Z5 rationalResolution 1 positiveDerivedSeed =
    fifthExt at hc
  rw [h, map_zero] at hc
  exact fifthExt_ne_zero hc.symm

example : twoFifths.hom (1 : ZMod 5) = ((2 / 5 : ℚ) : AddCircle (1 : ℚ)) :=
  twoFifths_value

example : doubleIntegers.hom (1 : ℤ) = (2 : ℤ) := by
  change (1 : ℤ) + 1 = 2
  rfl

example : (Abelian.extFunctorObj Z5 1).map doubleIntegers fifthExt = twoFifthsExt :=
  fifthExt_coefficient

example : rightDerivedCoyonedaObjAddEquiv Z5 rationalResolution 1
    (((preadditiveCoyoneda.obj (Opposite.op Z5)).rightDerived 1).map
      doubleIntegers positiveDerivedSeed) = twoFifthsExt := by
  rw [rightDerivedCoyonedaObjAddEquiv_naturality Z5 rationalResolution 1
    rationalResolution doubleRationalResolution positiveDerivedSeed]
  have hseed : rightDerivedCoyonedaObjAddEquiv Z5 rationalResolution 1 positiveDerivedSeed =
      fifthExt := comparison_derivedSeed Z5 rationalResolution 1 fifth fifth_cycle
  rw [hseed]
  exact fifthExt_coefficient

private abbrev sixResolution : InjectiveResolution Z6 := injectiveResolution Z6
private abbrev sixInclusion : Z6 ⟶ sixResolution.cocomplex.X 0 := sixResolution.ι.f 0

private abbrev sixCoefficient (x : ZMod 6) : Z ⟶ Z6 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 6) x)

private abbrev sixRepresentative (x : ZMod 6) : Z ⟶ sixResolution.cocomplex.X 0 :=
  sixCoefficient x ≫ sixInclusion

private theorem sixRepresentative_cycle (x : ZMod 6) :
    sixRepresentative x ≫ sixResolution.cocomplex.d 0 1 = 0 := by
  have hcycle : sixInclusion ≫ sixResolution.cocomplex.d 0 1 = 0 :=
    sixResolution.ι_f_zero_comp_complex_d
  exact (Category.assoc (sixCoefficient x) sixInclusion _).trans
    ((congrArg (fun m => sixCoefficient x ≫ m) hcycle).trans comp_zero)

private abbrev sixExt (x : ZMod 6) : Abelian.Ext Z Z6 0 :=
  sixResolution.extMk (sixRepresentative x) 1 rfl (sixRepresentative_cycle x)

private abbrev doubleSix : Z6 ⟶ Z6 := 𝟙 Z6 + 𝟙 Z6

private def doubleSixResolution :
    InjectiveResolution.Hom sixResolution sixResolution doubleSix where
  hom := 𝟙 sixResolution.cocomplex + 𝟙 sixResolution.cocomplex
  ι_f_zero_comp_hom_f_zero := by
    have hcoeff : ((CochainComplex.single₀ C).map doubleSix).f 0 =
        𝟙 (((CochainComplex.single₀ C).obj Z6).X 0) +
          𝟙 (((CochainComplex.single₀ C).obj Z6).X 0) := by
      dsimp only [doubleSix]
      rw [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_id,
        HomologicalComplex.add_f_apply, HomologicalComplex.id_f]
    rw [hcoeff, HomologicalComplex.add_f_apply, HomologicalComplex.id_f]
    simp only [Preadditive.comp_add, Preadditive.add_comp,
      Category.comp_id, Category.id_comp]

private theorem sixRepresentative_postcomp (x : ZMod 6) :
    sixRepresentative x ≫ doubleSixResolution.hom.f 0 = sixRepresentative (x + x) := by
  have hx : sixCoefficient (x + x) = sixCoefficient x + sixCoefficient x := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change z • (x + x) = z • x + z • x
    exact smul_add z x x
  change sixRepresentative x ≫ (𝟙 _ + 𝟙 _) = _
  rw [Preadditive.comp_add, Category.comp_id]
  change (sixCoefficient x ≫ sixInclusion) + (sixCoefficient x ≫ sixInclusion) =
    sixCoefficient (x + x) ≫ sixInclusion
  rw [hx, Preadditive.add_comp]

private theorem sixExt_coefficient (x : ZMod 6) :
    (Abelian.extFunctorObj Z 0).map doubleSix (sixExt x) = sixExt (x + x) := by
  change (sixExt x).comp (Abelian.Ext.mk₀ doubleSix) (add_zero 0) = _
  have h := sixResolution.extMk_comp_mk₀ (sixRepresentative x) 1 rfl
    (sixRepresentative_cycle x) doubleSixResolution
  exact h.trans (extMk_congr_hom sixResolution 0
    (sixRepresentative x ≫ doubleSixResolution.hom.f 0) (sixRepresentative (x + x))
    ((congrArg (fun m => m ≫ sixResolution.cocomplex.d 0 1)
      (sixRepresentative_postcomp x)).trans (sixRepresentative_cycle (x + x)))
    (sixRepresentative_cycle (x + x)) (sixRepresentative_postcomp x))

private theorem sixExt_four_ne_zero : sixExt 4 ≠ 0 := by
  intro h
  have hr : sixRepresentative 4 = 0 :=
    DerivedCoyoneda.extMk_zero_eq_zero Z sixResolution (sixRepresentative_cycle 4) h
  have hc : sixCoefficient 4 ≫ sixInclusion = (0 : Z ⟶ Z6) ≫ sixInclusion :=
    hr.trans (zero_comp (f := sixInclusion)).symm
  have : Mono sixInclusion := by
    change Mono (sixResolution.ι.f 0)
    infer_instance
  have hf : sixCoefficient 4 = 0 := (cancel_mono sixInclusion).mp hc
  have hv : (4 : ZMod 6) = 0 := by
    have hv := ConcreteCategory.congr_hom hf (1 : ℤ)
    change (LinearMap.toSpanSingleton ℤ (ZMod 6) 4) 1 = 0 at hv
    simpa only [LinearMap.toSpanSingleton_apply_one] using hv
  exact (by decide : (4 : ZMod 6) ≠ 0) hv

example : (sixCoefficient 1).hom (1 : ℤ) = (1 : ZMod 6) := by
  exact LinearMap.toSpanSingleton_apply_one ℤ (ZMod 6) (1 : ZMod 6)

example : (sixCoefficient 2).hom (1 : ℤ) = (2 : ZMod 6) := by
  exact LinearMap.toSpanSingleton_apply_one ℤ (ZMod 6) (2 : ZMod 6)

example : (sixCoefficient 4).hom (1 : ℤ) = (4 : ZMod 6) := by
  exact LinearMap.toSpanSingleton_apply_one ℤ (ZMod 6) (4 : ZMod 6)

example : doubleSix ≠ 𝟙 Z6 := by
  intro h
  have hh := ConcreteCategory.congr_hom h (1 : ZMod 6)
  change (1 : ZMod 6) + 1 = 1 at hh
  exact (by decide : (1 : ZMod 6) + 1 ≠ 1) hh

example : (Abelian.extFunctorObj Z 0).map doubleSix (sixExt 1) = sixExt 2 := by
  simpa only [show (1 : ZMod 6) + 1 = 2 by decide] using sixExt_coefficient 1

example : (Abelian.extFunctorObj Z 0).map doubleSix (sixExt 2) = sixExt 4 := by
  simpa only [show (2 : ZMod 6) + 2 = 4 by decide] using sixExt_coefficient 2

example : sixExt 4 ≠ 0 := sixExt_four_ne_zero

example : rightDerivedCoyonedaObjAddEquiv Z sixResolution 0
    (((preadditiveCoyoneda.obj (Opposite.op Z)).rightDerived 0).map doubleSix
      (derivedSeed Z sixResolution 0 (sixRepresentative 2) (sixRepresentative_cycle 2))) =
        sixExt 4 := by
  rw [rightDerivedCoyonedaObjAddEquiv_naturality Z sixResolution 0 sixResolution
    doubleSixResolution, comparison_derivedSeed]
  change (Abelian.extFunctorObj Z 0).map doubleSix (sixExt 2) = sixExt 4
  simpa only [show (2 : ZMod 6) + 2 = 4 by decide] using sixExt_coefficient 2

private abbrev NatU : CochainComplex C ℕ := (CochainComplex.single₀ C).obj Z
private abbrev NatS : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (biprod.inl : NatU ⟶ NatU ⊞ NatU)
    (biprod.snd : NatU ⊞ NatU ⟶ NatU) (by simp)

private def NatSplit : NatS.Splitting :=
  ShortComplex.Splitting.ofHasBinaryBiproduct NatU NatU

private abbrev NatSplits (n : ℕ) := NatSplit.map (HomologicalComplex.eval C (.up ℕ) n)
private abbrev embedding := ComplexShape.embeddingUpNat
private abbrev inImage := HomologicalComplex.extendDiagramSplitting NatS NatSplits embedding 0
private abbrev firstCoordinateIso :
    ((NatS.map (embedding.extendFunctor C)).map (eval C (.up ℤ) 0)).X₁ ≅ NatU.X 0 :=
  NatU.extendXIso embedding (rfl : embedding.f 0 = (0 : ℤ))
private abbrev middleCoordinateIso :
    ((NatS.map (embedding.extendFunctor C)).map (eval C (.up ℤ) 0)).X₂ ≅
      (NatU ⊞ NatU).X 0 :=
  (NatU ⊞ NatU).extendXIso embedding (rfl : embedding.f 0 = (0 : ℤ))

private theorem inImage_formula : inImage =
    (NatSplits 0).ofIso
      (NatS.mapNatIso
        (embedding.extendFunctorCompEvalIso C (rfl : embedding.f 0 = (0 : ℤ)))).symm := by
  classical
  let h : ∃ n : ℕ, embedding.f n = (0 : ℤ) := ⟨0, rfl⟩
  have hindex : ∀ (n : ℕ) (hn : embedding.f n = (0 : ℤ)),
      (NatSplits n).ofIso (NatS.mapNatIso (embedding.extendFunctorCompEvalIso C hn)).symm =
      (NatSplits 0).ofIso
        (NatS.mapNatIso
          (embedding.extendFunctorCompEvalIso C (rfl : embedding.f 0 = (0 : ℤ)))).symm := by
    intro n hn
    have hn0 : n = 0 := embedding.injective_f hn
    subst n
    rfl
  dsimp only [inImage]
  unfold HomologicalComplex.extendDiagramSplitting
  simp only [dite_eq_left h]
  exact hindex (Classical.choose h) (Classical.choose_spec h)

private theorem inImage_retraction : inImage.r ≫ firstCoordinateIso.hom =
    middleCoordinateIso.hom ≫ (biprod.fst : NatU ⊞ NatU ⟶ NatU).f 0 := by
  rw [inImage_formula]
  dsimp only [ShortComplex.Splitting.ofIso, ShortComplex.Splitting.map,
    ShortComplex.mapNatIso, ShortComplex.mapNatTrans, NatSplits, NatSplit,
    ShortComplex.Splitting.ofHasBinaryBiproduct,
    ComplexShape.Embedding.extendFunctorCompEvalIso]
  simp only [Iso.symm_hom, Iso.symm_inv]
  dsimp only [NatIso.ofComponents]
  change (middleCoordinateIso.hom ≫ (biprod.fst : NatU ⊞ NatU ⟶ NatU).f 0 ≫
    firstCoordinateIso.inv) ≫ firstCoordinateIso.hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem inImage_section : inImage.s ≫ middleCoordinateIso.hom =
    firstCoordinateIso.hom ≫ (biprod.inr : NatU ⟶ NatU ⊞ NatU).f 0 := by
  rw [inImage_formula]
  dsimp only [ShortComplex.Splitting.ofIso, ShortComplex.Splitting.map,
    ShortComplex.mapNatIso, ShortComplex.mapNatTrans, NatSplits, NatSplit,
    ShortComplex.Splitting.ofHasBinaryBiproduct,
    ComplexShape.Embedding.extendFunctorCompEvalIso]
  simp only [Iso.symm_hom, Iso.symm_inv]
  dsimp only [NatIso.ofComponents]
  change (firstCoordinateIso.hom ≫ (biprod.inr : NatU ⟶ NatU ⊞ NatU).f 0 ≫
    middleCoordinateIso.inv) ≫ middleCoordinateIso.hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

example : inImage.r ≫ firstCoordinateIso.hom =
    middleCoordinateIso.hom ≫ (biprod.fst : NatU ⊞ NatU ⟶ NatU).f 0 := inImage_retraction

example : inImage.s ≫ middleCoordinateIso.hom =
    firstCoordinateIso.hom ≫ (biprod.inr : NatU ⟶ NatU ⊞ NatU).f 0 := inImage_section

example : ((biprod.inl : NatU ⟶ NatU ⊞ NatU).f 0 ≫ middleCoordinateIso.inv ≫
    inImage.r ≫ firstCoordinateIso.hom).hom (1 : ℤ) = (1 : ℤ) := by
  have h : (biprod.inl : NatU ⟶ NatU ⊞ NatU).f 0 ≫ middleCoordinateIso.inv ≫
      inImage.r ≫ firstCoordinateIso.hom = 𝟙 (NatU.X 0) := by
    have hr := congrArg
      (fun m => (biprod.inl : NatU ⟶ NatU ⊞ NatU).f 0 ≫ middleCoordinateIso.inv ≫ m)
      inImage_retraction
    have hb : (biprod.inl : NatU ⟶ NatU ⊞ NatU).f 0 ≫
        (biprod.fst : NatU ⊞ NatU ⟶ NatU).f 0 = 𝟙 (NatU.X 0) :=
      by simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
        HomologicalComplex.congr_hom (biprod.inl_fst (X := NatU) (Y := NatU)) 0
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, hb] using hr
  have hv := ConcreteCategory.congr_hom h (1 : ℤ)
  let idAtZero : NatU.X 0 ⟶ NatU.X 0 := 𝟙 (NatU.X 0)
  have hid : (ConcreteCategory.hom idAtZero) (1 : ℤ) = (1 : ℤ) := by
    dsimp only [idAtZero]
    exact ConcreteCategory.id_apply (C := C) (X := NatU.X 0) (1 : ℤ)
  change _ = (ConcreteCategory.hom idAtZero) (1 : ℤ) at hv
  exact hv.trans hid

example : (firstCoordinateIso.inv ≫ inImage.s ≫ middleCoordinateIso.hom ≫
    (biprod.snd : NatU ⊞ NatU ⟶ NatU).f 0).hom (1 : ℤ) = (1 : ℤ) := by
  have h : firstCoordinateIso.inv ≫ inImage.s ≫ middleCoordinateIso.hom ≫
      (biprod.snd : NatU ⊞ NatU ⟶ NatU).f 0 = 𝟙 (NatU.X 0) := by
    have hs := congrArg
      (fun m => firstCoordinateIso.inv ≫ m ≫ (biprod.snd : NatU ⊞ NatU ⟶ NatU).f 0)
      inImage_section
    have hb : (biprod.inr : NatU ⟶ NatU ⊞ NatU).f 0 ≫
        (biprod.snd : NatU ⊞ NatU ⟶ NatU).f 0 = 𝟙 (NatU.X 0) :=
      by simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
        HomologicalComplex.congr_hom (biprod.inr_snd (X := NatU) (Y := NatU)) 0
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, hb] using hs
  have hv := ConcreteCategory.congr_hom h (1 : ℤ)
  let idAtZero : NatU.X 0 ⟶ NatU.X 0 := 𝟙 (NatU.X 0)
  have hid : (ConcreteCategory.hom idAtZero) (1 : ℤ) = (1 : ℤ) := by
    dsimp only [idAtZero]
    exact ConcreteCategory.id_apply (C := C) (X := NatU.X 0) (1 : ℤ)
  change _ = (ConcreteCategory.hom idAtZero) (1 : ℤ) at hv
  exact hv.trans hid

#print axioms fifthExt_ne_zero
#print axioms comparison_derivedSeed
#print axioms fifthExt_coefficient
#print axioms sixExt_coefficient
#print axioms inImage_retraction
#print axioms inImage_section

/- Positive augmented comparison values for the supplied rational resolution. -/

private def augmentedPositiveHomologySeed :
    (((preadditiveCoyoneda.obj (Opposite.op Z5)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj rationalResolution.cocomplex).homology 1 :=
  let hE := homologyDataExt Z5 rationalResolution 1
  let c : hE.K := ⟨fifth, fifth_cycle⟩
  ((mappedCocomplex Z5 rationalResolution).sc 1).homologyπ (hE.cyclesIso.inv c)

private def augmentedPositiveValue :
    ((preadditiveCoyoneda.obj (Opposite.op Z5)).rightDerived 1).obj Z :=
  (preadditiveCoyoneda.obj (Opposite.op Z5)).augmentedResolutionToRightDerivedHom
    rationalResolution.cocomplex rationalResolution.ι 1 augmentedPositiveHomologySeed

private theorem augmentedPositiveValue_ext :
    rightDerivedCoyonedaObjAddEquiv Z5 rationalResolution 1 augmentedPositiveValue =
      fifthExt :=
  augmentedInjectiveResolutionExtValue_cocycle Z5 rationalResolution 1 fifth fifth_cycle

private theorem augmentedPositiveValue_nonzero : augmentedPositiveValue ≠ 0 := by
  intro h
  have he := augmentedPositiveValue_ext
  rw [h, map_zero] at he
  exact fifthExt_ne_zero he.symm

private def mappedAugmentedPositiveValue :
    ((preadditiveCoyoneda.obj (Opposite.op Z5)).rightDerived 1).obj Z :=
  (preadditiveCoyoneda.obj (Opposite.op Z5)).augmentedResolutionToRightDerivedHom
    rationalResolution.cocomplex rationalResolution.ι 1
    (HomologicalComplex.homologyMap
      (((preadditiveCoyoneda.obj (Opposite.op Z5)).mapHomologicalComplex
        (ComplexShape.up ℕ)).map doubleRationalResolution.hom) 1
      augmentedPositiveHomologySeed)

private theorem mappedAugmentedPositiveValue_ext :
    rightDerivedCoyonedaObjAddEquiv Z5 rationalResolution 1 mappedAugmentedPositiveValue =
      twoFifthsExt := by
  have h := augmentedInjectiveResolutionExtValue_naturality Z5
    rationalResolution rationalResolution 1 doubleRationalResolution augmentedPositiveHomologySeed
  change rightDerivedCoyonedaObjAddEquiv Z5 rationalResolution 1 mappedAugmentedPositiveValue =
    (rightDerivedCoyonedaObjAddEquiv Z5 rationalResolution 1 augmentedPositiveValue).comp
      (Abelian.Ext.mk₀ doubleIntegers) (add_zero 1) at h
  rw [augmentedPositiveValue_ext] at h
  exact h.trans fifthExt_coefficient

private theorem twoFifthsExt_nonzero : twoFifthsExt ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ := extOne_zero_has_boundary rationalResolution twoFifths twoFifths_cycle h
  let d : rationalResolution.cocomplex.X 0 ⟶ rationalResolution.cocomplex.X 1 :=
    rationalResolution.cocomplex.d 0 1
  have hg0 : g = 0 := hom_five_to_rationals_eq_zero g
  have hcomp := congrArg (fun f : Z5 ⟶ rationalResolution.cocomplex.X 0 => f ≫ d) hg0
  have hboundary : (0 : Z5 ⟶ rationalResolution.cocomplex.X 1) = twoFifths :=
    (Category.zero_comp d).symm.trans (hcomp.symm.trans hg)
  have hv := ConcreteCategory.congr_hom hboundary (1 : ZMod 5)
  change (0 : AddCircle (1 : ℚ)) = twoFifths.hom (1 : ZMod 5) at hv
  rw [twoFifths_value] at hv
  have hz := hv.symm
  rw [AddCircle.coe_eq_zero_iff] at hz
  obtain ⟨n, hn⟩ := hz
  have hden := congrArg Rat.den hn
  simp only [zsmul_one, Rat.den_intCast] at hden
  norm_num at hden

example : augmentedPositiveValue ≠ 0 := augmentedPositiveValue_nonzero

example : augmentedPositiveHomologySeed ≠ 0 := by
  intro h
  apply augmentedPositiveValue_nonzero
  change (preadditiveCoyoneda.obj (Opposite.op Z5)).augmentedResolutionToRightDerivedHom
    rationalResolution.cocomplex rationalResolution.ι 1 augmentedPositiveHomologySeed = 0
  rw [h, map_zero]

example : rightDerivedCoyonedaObjAddEquiv Z5 rationalResolution 1 augmentedPositiveValue =
    rationalResolution.extMk fifth 2 rfl fifth_cycle := augmentedPositiveValue_ext

example : rightDerivedCoyonedaObjAddEquiv Z5 rationalResolution 1 mappedAugmentedPositiveValue =
    rationalResolution.extMk twoFifths 2 rfl twoFifths_cycle := mappedAugmentedPositiveValue_ext

example : mappedAugmentedPositiveValue ≠ 0 := by
  intro h
  have he := mappedAugmentedPositiveValue_ext
  rw [h, map_zero] at he
  exact twoFifthsExt_nonzero he.symm

end MathlibExtTest.PositiveCoefficientResolutionValue
