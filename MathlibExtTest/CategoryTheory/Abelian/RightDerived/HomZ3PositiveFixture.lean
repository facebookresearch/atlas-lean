/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ConnectingNaturality
public import MathlibExt.CategoryTheory.Abelian.RightDerived.Precomposition
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic

/-!
# A nonzero connecting class for Hom from the module of order three

The short exact row `ℤ --3→ ℤ → ℤ/3` supplies the connecting image of the quotient identity
for `Hom_ℤ(ℤ/3,-)`. There are no nonzero maps from `ℤ/3` to `ℤ`, so exactness makes this boundary
injective. Its image is nonzero and killed by three, and multiplication by two changes it.
The native derived-Coyoneda comparison identifies it with a nonzero class in `Ext¹(ℤ/3,ℤ)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomZ3PositiveFixture

abbrev C := ModuleCat.{0} ℤ
abbrev E := AddCommGrpCat.{0}
abbrev Z : C := ModuleCat.of ℤ ℤ
abbrev Q : C := ModuleCat.of ℤ (ZMod 3)
abbrev F : C ⥤ E := preadditiveCoyoneda.obj (Opposite.op Q)

def multiplicationThree : Z ⟶ Z := (3 : ℤ) • 𝟙 Z
def quotient : Z ⟶ Q := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 3) 1)

theorem quotient_apply (z : ℤ) : quotient.hom z = (z : ZMod 3) := by
  simp [quotient, LinearMap.toSpanSingleton_apply, zsmul_eq_mul]

theorem multiplicationThree_quotient : multiplicationThree ≫ quotient = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change quotient.hom ((3 : ℤ) * z) = 0
  rw [quotient_apply, Int.cast_mul]
  change (3 : ZMod 3) * (z : ZMod 3) = 0
  rw [show (3 : ZMod 3) = 0 from ZMod.natCast_self 3, zero_mul]

abbrev S : ShortComplex C :=
  ShortComplex.mk multiplicationThree quotient multiplicationThree_quotient

theorem shortExact : S.ShortExact := by
  have hf : Function.Injective multiplicationThree.hom := by
    intro x y h
    change (3 : ℤ) * x = 3 * y at h
    exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) h
  have hg : Function.Surjective quotient.hom := by
    intro a
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (n := 3) a
    exact ⟨z, (quotient_apply z).trans hz⟩
  have hm : Mono multiplicationThree := (ModuleCat.mono_iff_injective _).2 hf
  have he : Epi quotient := (ModuleCat.epi_iff_surjective _).2 hg
  refine ShortComplex.ShortExact.mk' ?_ hm he
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  have hcast : (z : ZMod 3) = 0 := (quotient_apply z).symm.trans hz
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).1 hcast
  exact ⟨a, ha.symm⟩

theorem hom_integer_eq_zero (f : Q ⟶ Z) : f = 0 := by
  ext x
  have hx : (3 : ℕ) • f.hom x = 0 := by
    rw [← map_nsmul]
    have hthree : (3 : ℕ) • x = 0 := by
      rw [nsmul_eq_mul]
      change (3 : ZMod 3) * (x : ZMod 3) = 0
      rw [show (3 : ZMod 3) = 0 from ZMod.natCast_self 3, zero_mul]
    rw [hthree, map_zero]
  exact (smul_eq_zero.mp hx).resolve_left (by norm_num)

theorem quotient_has_no_section : ¬ ∃ s : Q ⟶ Z, s ≫ quotient = 𝟙 Q := by
  rintro ⟨s, hs⟩
  rw [hom_integer_eq_zero s, zero_comp] at hs
  have h := ConcreteCategory.congr_hom hs (1 : ZMod 3)
  exact (by decide : (0 : ZMod 3) ≠ 1) h

theorem homFunctor_integer_isZero : IsZero (F.obj Z) := by
  rw [IsZero.iff_id_eq_zero]
  apply AddCommGrpCat.ext
  intro f
  change f = 0
  exact hom_integer_eq_zero f

theorem zeroth_integer_isZero : IsZero ((F.rightDerived 0).obj Z) :=
  (Iso.isZero_iff (F.rightDerivedZeroIsoSelf.app Z)).2 homFunctor_integer_isZero

def quotientIdentityClass : (F.rightDerived 0).obj Q :=
  (F.toRightDerivedZero.app Q).hom (show F.obj Q from 𝟙 Q)

def boundary : (F.rightDerived 0).obj Q ⟶ (F.rightDerived 1).obj Z :=
  (F.rightDerivedConnecting 0).app ⟨S, shortExact⟩

instance boundary_mono : Mono boundary := by
  obtain ⟨w, h⟩ := RightDerivedDelta.RDexact_C F 0 S shortExact
    (injectiveResolution Z) (injectiveResolution Q)
  exact h.mono_g (zeroth_integer_isZero.eq_of_src _ _)

theorem quotientIdentityClass_ne_zero : quotientIdentityClass ≠ 0 := by
  intro h
  let e : F.obj Q := 𝟙 Q
  have hzero : (F.toRightDerivedZero.app Q).hom e = (F.toRightDerivedZero.app Q).hom 0 := by
    rw [map_zero]
    exact h
  have he : e = 0 :=
    (AddCommGrpCat.mono_iff_injective (F.toRightDerivedZero.app Q)).1
      (inferInstance : Mono (F.toRightDerivedZero.app Q)) hzero
  have hid : (𝟙 Q : Q ⟶ Q) = 0 := he
  have hone := ConcreteCategory.congr_hom hid (1 : ZMod 3)
  exact (by decide : (1 : ZMod 3) ≠ 0) hone

def rawClass : (F.rightDerived 1).obj Z := boundary.hom quotientIdentityClass

theorem rawClass_ne_zero : rawClass ≠ 0 := by
  intro h
  apply quotientIdentityClass_ne_zero
  apply (AddCommGrpCat.mono_iff_injective boundary).1 (inferInstance : Mono boundary)
  simpa only [rawClass, map_zero] using h

theorem three_smul_identity : (3 : ℕ) • (𝟙 Q : Q ⟶ Q) = 0 := by
  ext x
  change (3 : ℕ) • x = 0
  rw [nsmul_eq_mul]
  change (3 : ZMod 3) * (x : ZMod 3) = 0
  rw [show (3 : ZMod 3) = 0 from ZMod.natCast_self 3, zero_mul]

theorem rawClass_three : (3 : ℕ) • rawClass = 0 := by
  let e : F.obj Q := 𝟙 Q
  have he : (3 : ℕ) • e = 0 := three_smul_identity
  have hzero : (3 : ℕ) • quotientIdentityClass = 0 := by
    change (3 : ℕ) • (F.toRightDerivedZero.app Q).hom e = 0
    rw [← map_nsmul (F.toRightDerivedZero.app Q).hom 3 e, he, map_zero]
  change (3 : ℕ) • boundary.hom quotientIdentityClass = 0
  rw [← map_nsmul boundary.hom 3 quotientIdentityClass, hzero, map_zero]

theorem twice_rawClass_ne_self : (2 : ℕ) • rawClass ≠ rawClass := by
  intro h
  apply rawClass_ne_zero
  have h' : rawClass + rawClass = rawClass + 0 := by simpa only [two_nsmul, add_zero] using h
  exact add_left_cancel h'

abbrev extIso : (F.rightDerived 1).obj Z ≅
    AddCommGrpCat.of (CategoryTheory.Abelian.Ext Q Z 1) :=
  (CategoryTheory.Abelian.rightDerivedCoyonedaIsoExtFunctorObj Q 1).app Z

def extClass : CategoryTheory.Abelian.Ext Q Z 1 := extIso.hom.hom rawClass

theorem extClass_ne_zero : extClass ≠ 0 := by
  intro h
  apply rawClass_ne_zero
  have hi := ConcreteCategory.congr_hom extIso.hom_inv_id rawClass
  change extIso.inv.hom (extIso.hom.hom rawClass) = rawClass at hi
  rw [← extClass, h, map_zero] at hi
  exact hi.symm

theorem extClass_three : (3 : ℕ) • extClass = 0 := by
  change (3 : ℕ) • extIso.hom.hom rawClass = 0
  rw [← map_nsmul extIso.hom.hom 3 rawClass, rawClass_three, map_zero]

def twice : F ⟶ F := (2 : ℤ) • 𝟙 F

theorem derived_twice_zero_value :
    (NatTrans.rightDerived twice 0).app Q quotientIdentityClass =
      (2 : ℕ) • quotientIdentityClass := by
  let e : F.obj Q := 𝟙 Q
  have h := ConcreteCategory.congr_hom
    (NatTrans.rightDerived_toRightDerivedZero twice Q) e
  change (NatTrans.rightDerived twice 0).app Q quotientIdentityClass =
    (F.toRightDerivedZero.app Q).hom ((twice.app Q).hom e) at h
  have ht : (twice.app Q).hom e = (2 : ℕ) • e := by
    change (2 : ℤ) • e = (2 : ℕ) • e
    simp only [two_zsmul, two_nsmul]
  rw [ht] at h
  exact h.trans (map_nsmul (F.toRightDerivedZero.app Q).hom 2 e)

theorem derived_twice_value :
    (NatTrans.rightDerived twice 1).app Z rawClass = (2 : ℕ) • rawClass := by
  have h := ConcreteCategory.congr_hom
    (CategoryTheory.Functor.RightDerived.canonicalConnecting_naturality_functor
      twice 0 ⟨S, shortExact⟩) quotientIdentityClass
  change (NatTrans.rightDerived twice 1).app Z rawClass =
    boundary.hom ((NatTrans.rightDerived twice 0).app Q quotientIdentityClass) at h
  rw [derived_twice_zero_value] at h
  exact h.trans (map_nsmul boundary.hom 2 quotientIdentityClass)

end HomZ3PositiveFixture
