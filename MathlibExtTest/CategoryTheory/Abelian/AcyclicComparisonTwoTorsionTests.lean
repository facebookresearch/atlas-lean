/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.AcyclicResolutionCharacteristicTwo
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Objectwise two-torsion comparisons and a nonzero derived boundary

The ambient category is the category of integer modules. The coefficient object is ZMod 2,
while the nonsplit middle object ZMod 4 is not killed by two. Actual projective and injective
resolutions test the acyclic comparisons, including the computed augmented inverse.

For the native additive functor Hom(ZMod 2, -), the quotient ZMod 4 → ZMod 2 induces the zero
map. The canonical right-derived exact sequence therefore makes the degree-zero connecting
map injective. Its value on the identity of ZMod 2 is nonzero, and both the adjacent sign and
the normalization conjugate preserve this actual connecting class.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite

namespace MathlibExtTest.AcyclicComparisonTwoTorsion

private abbrev C := ModuleCat.{0} ℤ
private abbrev N : C := ModuleCat.of ℤ (ZMod 2)
private abbrev M : C := ModuleCat.of ℤ (ZMod 4)

private theorem hN : IsKilledBy N 2 := by
  change 2 • (𝟙 N : N ⟶ N) = 0
  ext x
  change (2 : ℕ) • x = (0 : ZMod 2)
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private def inclusionAdd : ZMod 2 →+ ZMod 4 :=
  ZMod.lift 2 ⟨2 • Int.castAddHom (ZMod 4), by decide⟩

private def inclusion : N ⟶ M := ModuleCat.ofHom inclusionAdd.toIntLinearMap

private def quotient : M ⟶ N :=
  ModuleCat.ofHom (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

private theorem inclusion_one : inclusion.hom (1 : ZMod 2) = (2 : ZMod 4) := by
  change inclusionAdd (1 : ZMod 2) = (2 : ZMod 4)
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, inclusionAdd, ZMod.lift_coe]
  decide

private theorem quotient_one : quotient.hom (1 : ZMod 4) = (1 : ZMod 2) := by
  change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (1 : ZMod 4) = 1
  exact map_one _

private theorem quotient_two : quotient.hom (2 : ZMod 4) = (0 : ZMod 2) := by
  change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (2 : ZMod 4) = 0
  decide

private theorem quotient_three : quotient.hom (3 : ZMod 4) = (1 : ZMod 2) := by
  change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (3 : ZMod 4) = 1
  decide

private theorem quotient_eq_zero_of_two_nsmul (z : ZMod 4)
    (hz : (2 : ℕ) • z = 0) : quotient.hom z = 0 := by
  fin_cases z
  · exact quotient.hom.map_zero
  · exact False.elim ((by decide : (2 : ℕ) • (1 : ZMod 4) ≠ 0) hz)
  · exact quotient_two
  · exact False.elim ((by decide : (2 : ℕ) • (3 : ZMod 4) ≠ 0) hz)

private instance : Mono inclusion :=
  (ModuleCat.mono_iff_injective inclusion).mpr (by
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · change inclusion.hom (0 : ZMod 2) = inclusion.hom (1 : ZMod 2) at h
      have h' : (0 : ZMod 4) = 2 :=
        inclusion.hom.map_zero.symm.trans (h.trans inclusion_one)
      exact False.elim ((by decide : (0 : ZMod 4) ≠ 2) h')
    · change inclusion.hom (1 : ZMod 2) = inclusion.hom (0 : ZMod 2) at h
      have h' : (2 : ZMod 4) = 0 :=
        inclusion_one.symm.trans (h.trans inclusion.hom.map_zero)
      exact False.elim ((by decide : (2 : ZMod 4) ≠ 0) h')
    · rfl)

private instance : Epi quotient :=
  (ModuleCat.epi_iff_surjective quotient).mpr (ZMod.castHom_surjective (by norm_num : 2 ∣ 4))

private def S : ShortComplex C := ShortComplex.mk inclusion quotient (by
  ext x
  change quotient.hom (inclusion.hom x) = (0 : ZMod 2)
  fin_cases x
  · change quotient.hom (inclusion.hom (0 : ZMod 2)) = 0
    exact (congrArg quotient.hom inclusion.hom.map_zero).trans quotient.hom.map_zero
  · change quotient.hom (inclusion.hom (1 : ZMod 2)) = 0
    exact (congrArg quotient.hom inclusion_one).trans quotient_two)

private theorem hS : S.ShortExact where
  exact := by
    rw [S.exact_iff_of_hasForget]
    change ∀ x : ZMod 4, quotient.hom x = 0 → ∃ y : ZMod 2, inclusion.hom y = x
    intro x hx
    fin_cases x
    · exact ⟨0, inclusion.hom.map_zero⟩
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (quotient_one.symm.trans hx))
    · exact ⟨1, inclusion_one⟩
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (quotient_three.symm.trans hx))
  mono_f := by
    change Mono inclusion
    infer_instance
  epi_g := by
    change Epi quotient
    infer_instance

private def sequence : ShortComplex.ShortExactSequences C := ⟨S, hS⟩

example : inclusion.hom (1 : ZMod 2) = (2 : ZMod 4) := inclusion_one

example : quotient.hom (1 : ZMod 4) = (1 : ZMod 2) := quotient_one

example : ¬ IsKilledBy M 2 := by
  intro h
  have hv := congrArg (fun f : M ⟶ M => f.hom (1 : ZMod 4)) h
  change (2 : ℕ) • (1 : ZMod 4) = 0 at hv
  exact (by decide : (2 : ℕ) • (1 : ZMod 4) ≠ 0) hv

example : ¬ ∃ s : N ⟶ M, s ≫ quotient = 𝟙 N := by
  rintro ⟨s, hs⟩
  have hk : 2 • s = 0 := hN.nsmul_hom_source s
  have h2 := congrArg (fun f : N ⟶ M => f.hom (1 : ZMod 2)) hk
  have hv := congrArg (fun f : N ⟶ N => f.hom (1 : ZMod 2)) hs
  change (2 : ℕ) • s.hom (1 : ZMod 2) = 0 at h2
  change quotient.hom (s.hom (1 : ZMod 2)) = (1 : ZMod 2) at hv
  have hz := quotient_eq_zero_of_two_nsmul (s.hom (1 : ZMod 2)) h2
  exact (by decide : (0 : ZMod 2) ≠ 1) (hz.symm.trans hv)

private abbrev E : C ⥤ C := 𝟭 C
private def I : InjectiveResolution N := InjectiveResolution.of N
private def P : ProjectiveResolution N := projectiveResolution N
private theorem hI : ∀ q j : ℕ, IsZero ((E.rightDerived (j + 1)).obj (I.cocomplex.X q)) :=
  InjectiveResolution.normalizationInjectiveTerms_acyclic I E

private def zeroIso : (E.rightDerived 0).obj N ≅ N := E.rightDerivedZeroIsoSelf.app N
private def derivedUnit : (E.rightDerived 0).obj N := zeroIso.inv.hom (1 : ZMod 2)
private def comparison : (E.rightDerived 0).obj N ≅
    ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology 0 :=
  E.rightDerivedObjIsoHomologyOfAcyclicResolution I.cocomplex I.ι hI 0
private def homologyUnit := comparison.hom.hom derivedUnit
private def detector := E.augmentedResolutionToRightDerivedHom I.cocomplex I.ι 0 ≫ zeroIso.hom

private theorem unit_detected : detector.hom homologyUnit = (1 : ZMod 2) := by
  have hi := E.augmentedResolutionToRightDerivedHom_eq_retained_inv_of_twoTorsion
    hN I.cocomplex I.ι hI 0
  have hc : comparison.hom ≫ detector = zeroIso.hom := by
    calc
      _ = comparison.hom ≫ (comparison.inv ≫ zeroIso.hom) :=
        congrArg (fun f => comparison.hom ≫ (f ≫ zeroIso.hom)) hi
      _ = zeroIso.hom := comparison.hom_inv_id_assoc zeroIso.hom
  have hv := congrArg (fun f : (E.rightDerived 0).obj N ⟶ N => f.hom derivedUnit) hc
  exact hv.trans (ModuleCat.hom_inv_apply zeroIso (1 : ZMod 2))

example : detector.hom homologyUnit = (1 : ZMod 2) := unit_detected

example : homologyUnit ≠ 0 := by
  intro h
  have hz := (congrArg detector.hom h).trans detector.hom.map_zero
  exact (by decide : (1 : ZMod 2) ≠ 0) (unit_detected.symm.trans hz)

example (n : ℕ) :
    E.rightDerivedObjIsoHomologyOfAcyclicResolution I.cocomplex I.ι hI n =
      I.isoRightDerivedObj E n :=
  E.rightDerivedAcyclicComparison_injective_of_twoTorsion hN I hI n

example (n : ℕ) :
    E.leftDerivedObjIsoHomologyOfAcyclicResolution P.complex P.π
        (ProjectiveResolution.normalizationProjectiveTerms_acyclic P E) n =
      P.isoLeftDerivedObj E n :=
  ProjectiveResolution.leftDerivedAcyclicComparison_of_twoTorsion E hN P n

example (n : ℕ) : ((E.rightDerived n).acyclicResolutionNormalizationIso n).app N =
    Iso.refl ((E.rightDerived n).obj N) := E.rightDerived_normalizationIso_app_eq_refl hN n

private abbrev F : C ⥤ AddCommGrpCat.{0} := preadditiveCoyoneda.obj (op N)

private theorem hom_quotient_zero (f : N ⟶ M) : f ≫ quotient = 0 := by
  ext x
  have h2 := congrArg (fun g : N ⟶ M => g.hom x) (hN.nsmul_hom_source f)
  change (2 : ℕ) • f.hom x = 0 at h2
  change quotient.hom (f.hom x) = 0
  exact quotient_eq_zero_of_two_nsmul (f.hom x) h2

private theorem mapped_quotient_zero : F.map quotient = 0 := by
  apply AddCommGrpCat.ext
  intro f
  change f ≫ quotient = 0
  exact hom_quotient_zero f

private theorem derived_quotient_zero : (F.rightDerived 0).map quotient = 0 := by
  apply (cancel_mono (F.rightDerivedZeroIsoSelf.hom.app N)).mp
  calc
    (F.rightDerived 0).map quotient ≫ F.rightDerivedZeroIsoSelf.hom.app N =
        F.rightDerivedZeroIsoSelf.hom.app M ≫ F.map quotient :=
      F.rightDerivedZeroIsoSelf.hom.naturality quotient
    _ = 0 ≫ F.rightDerivedZeroIsoSelf.hom.app N := by
      rw [mapped_quotient_zero, comp_zero, zero_comp]

private def δ : (F.rightDerived 0).obj N ⟶ (F.rightDerived 1).obj N :=
  (F.rightDerivedConnecting 0).app sequence

private theorem boundary_injective : Function.Injective δ := by
  obtain ⟨w, hw⟩ := RightDerivedDelta.RDexact_C F 0 S hS
    (injectiveResolution S.X₁) (injectiveResolution S.X₃)
  have he := (ShortComplex.ab_exact_iff _).mp hw
  intro x y hxy
  have hz : δ (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨z, hz⟩ := he (x - y) hz
  have hzero : x - y = 0 := by
    have hv := congrArg (fun f : (F.rightDerived 0).obj M ⟶ (F.rightDerived 0).obj N =>
      f z) derived_quotient_zero
    exact hz.symm.trans hv
  exact sub_eq_zero.mp hzero

private def identityClass : (F.rightDerived 0).obj N :=
  (F.rightDerivedZeroIsoSelf.inv.app N) (𝟙 N : N ⟶ N)
private def boundaryClass : (F.rightDerived 1).obj N := δ identityClass

private theorem identityClass_nonzero : identityClass ≠ 0 := by
  intro h
  have hv := congrArg (F.rightDerivedZeroIsoSelf.hom.app N) h
  have hi : (F.rightDerivedZeroIsoSelf.hom.app N) identityClass = (𝟙 N : N ⟶ N) :=
    congrArg (fun f : F.obj N ⟶ F.obj N => f (𝟙 N : N ⟶ N))
      (F.rightDerivedZeroIsoSelf.app N).inv_hom_id
  have hz : (𝟙 N : N ⟶ N) = 0 := hi.symm.trans
    (hv.trans (F.rightDerivedZeroIsoSelf.hom.app N).hom.map_zero)
  have h1 := congrArg (fun f : N ⟶ N => f.hom (1 : ZMod 2)) hz
  change (1 : ZMod 2) = 0 at h1
  exact (by decide : (1 : ZMod 2) ≠ 0) h1

private theorem higher_boundary_nonzero : boundaryClass ≠ 0 := by
  intro h
  exact identityClass_nonzero (boundary_injective (h.trans δ.hom.map_zero.symm))

example : boundaryClass ≠ 0 := higher_boundary_nonzero

example : (-δ) identityClass = boundaryClass := by
  have hs := F.rightDerivedConnecting_sign_of_twoTorsion sequence hN 0
  change ((-1 : ℤ) ^ (0 + 1)) • δ = δ at hs
  have he : -δ = δ := by simpa only [zero_add, pow_one, neg_one_zsmul] using hs
  exact congrArg (fun f => f identityClass) he

example :
    (((F.rightDerived 0).acyclicResolutionNormalizationIso 0).hom.app N ≫ δ ≫
      ((F.rightDerived 1).acyclicResolutionNormalizationIso 1).inv.app N) identityClass =
        boundaryClass :=
  congrArg (fun f => f identityClass)
    (F.rightDerivedConnecting_normalization_conjugate_of_twoTorsion sequence hN 0)

private theorem hIF : ∀ q j : ℕ, IsZero ((F.rightDerived (j + 1)).obj (I.cocomplex.X q)) :=
  InjectiveResolution.normalizationInjectiveTerms_acyclic I F

private def higherComparison : (F.rightDerived 1).obj N ≅
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology 1 :=
  F.rightDerivedObjIsoHomologyOfAcyclicResolution I.cocomplex I.ι hIF 1

private def acyclicBoundary := higherComparison.hom boundaryClass

example : F.augmentedResolutionToRightDerivedHom I.cocomplex I.ι 1 acyclicBoundary =
    boundaryClass := by
  have hi := F.augmentedResolutionToRightDerivedHom_eq_retained_inv_of_twoTorsion
    hN I.cocomplex I.ι hIF 1
  have hc : higherComparison.inv acyclicBoundary = boundaryClass :=
    congrArg (fun f : (F.rightDerived 1).obj N ⟶ (F.rightDerived 1).obj N => f boundaryClass)
      higherComparison.hom_inv_id
  exact (congrArg (fun f => f acyclicBoundary) hi).trans hc

example : acyclicBoundary ≠ 0 := by
  intro h
  have hi : higherComparison.inv acyclicBoundary = boundaryClass :=
    congrArg (fun f : (F.rightDerived 1).obj N ⟶ (F.rightDerived 1).obj N => f boundaryClass)
      higherComparison.hom_inv_id
  exact higher_boundary_nonzero (hi.symm.trans
    ((congrArg higherComparison.inv h).trans higherComparison.inv.hom.map_zero))

example : IsKilledBy
    (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology 1) 2 :=
  F.rightDerivedAcyclicHomology_isKilledBy hN I.cocomplex I.ι hIF 1

end MathlibExtTest.AcyclicComparisonTwoTorsion
