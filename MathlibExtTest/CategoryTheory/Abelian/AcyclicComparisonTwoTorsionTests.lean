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
public import MathlibExt.CategoryTheory.Abelian.DerivedKilledBy
public import MathlibExt.CategoryTheory.Abelian.RightDerived.AcyclicResolutionLiftComposition
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.CategoryTheory.Retract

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


/-! A termwise Hom-acyclic resolution with genuinely noninjective terms. -/

open HomologicalComplex
open scoped ZeroObject

private abbrev modelCircle : C := ModuleCat.of ℤ (AddCircle (1 : ℚ))
private abbrev modelThird : C := ModuleCat.of ℤ (ZMod 3)
private abbrev modelNinth : C := ModuleCat.of ℤ (ZMod 9)
private abbrev modelSummand : C := modelCircle ⊞ modelThird
private def modelJ : InjectiveResolution N := injectiveResolution N

private instance : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩

private instance modelCircle_injective : Injective modelCircle :=
  Module.injective_object_of_injective_module ℤ (AddCircle (1 : ℚ))
    (inj := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).injective)

private theorem modelHom_killed_two (Y : C) : IsKilledBy (F.obj Y) 2 := by
  change (2 : ℕ) • (𝟙 (F.obj Y)) = 0
  apply AddCommGrpCat.ext
  intro f
  change (2 : ℕ) • f = 0
  exact hN.nsmul_hom_source f

private theorem modelThird_killed_three : IsKilledBy modelThird 3 := by
  change (3 : ℕ) • (𝟙 modelThird) = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : ℕ) • x = (0 : ZMod 3)
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem modelRFThird_killed_two (n : ℕ) :
    IsKilledBy ((F.rightDerived n).obj modelThird) 2 := by
  let J := injectiveResolution modelThird
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
  have hterm : IsKilledBy (K.X n) 2 := modelHom_killed_two (J.cocomplex.X n)
  have hc : IsKilledBy (K.cycles n) 2 := hterm.of_mono (HomologicalComplex.iCycles K n)
  have hh : IsKilledBy (K.homology n) 2 := hc.of_epi (HomologicalComplex.homologyπ K n)
  exact hh.of_iso (J.isoRightDerivedObj F n).symm

private theorem modelRFThird_zero (n : ℕ) : IsZero ((F.rightDerived n).obj modelThird) := by
  rw [IsZero.iff_id_eq_zero]
  have h2 := modelRFThird_killed_two n
  have h3 := F.rightDerived_obj_isKilledBy modelThird_killed_three n
  change (2 : ℕ) • (𝟙 ((F.rightDerived n).obj modelThird)) = 0 at h2
  change (3 : ℕ) • (𝟙 ((F.rightDerived n).obj modelThird)) = 0 at h3
  have h3' : (2 : ℕ) • (𝟙 ((F.rightDerived n).obj modelThird)) +
      𝟙 ((F.rightDerived n).obj modelThird) = 0 := by
    calc
      _ = (2 + 1 : ℕ) • (𝟙 ((F.rightDerived n).obj modelThird)) := by
        rw [add_nsmul, one_nsmul]
      _ = 0 := h3
  rw [h2, zero_add] at h3'
  exact h3'

private theorem modelRF_biprod_zero (X Y : C) (n : ℕ)
    (hX : IsZero ((F.rightDerived n).obj X)) (hY : IsZero ((F.rightDerived n).obj Y)) :
    IsZero ((F.rightDerived n).obj (X ⊞ Y)) := by
  rw [IsZero.iff_id_eq_zero]
  let R := F.rightDerived n
  have ht := congrArg R.map (biprod.total (X := X) (Y := Y))
  rw [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at ht
  have hx : R.map (biprod.inl : X ⟶ X ⊞ Y) = 0 := hX.eq_of_src _ _
  have hy : R.map (biprod.inr : Y ⟶ X ⊞ Y) = 0 := hY.eq_of_src _ _
  rw [hx, hy, comp_zero, comp_zero, add_zero] at ht
  exact ht.symm

private theorem modelSummand_acyclic (n : ℕ) :
    IsZero ((F.rightDerived (n + 1)).obj modelSummand) :=
  modelRF_biprod_zero modelCircle modelThird (n + 1)
    (F.isZero_rightDerived_obj_injective_succ n modelCircle) (modelRFThird_zero (n + 1))

private def modelDiskObject : ℕ → C
  | 0 => modelSummand
  | 1 => modelSummand
  | _ => 0

private def modelDiskDifferential : ∀ q, modelDiskObject q ⟶ modelDiskObject (q + 1)
  | 0 => 𝟙 modelSummand
  | _ + 1 => 0

private def modelDisk : CochainComplex C ℕ :=
  CochainComplex.of modelDiskObject modelDiskDifferential (by
    intro q
    cases q <;> simp only [modelDiskDifferential, comp_zero, zero_comp])

private def modelDiskHomotopyComponent : ∀ i j, modelDisk.X i ⟶ modelDisk.X j
  | 1, 0 => 𝟙 modelSummand
  | _, _ => 0

private def modelDiskContraction : Homotopy (𝟙 modelDisk) 0 where
  hom := modelDiskHomotopyComponent
  zero := by
    intro i j hij
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (hij (by rfl))
        | succ j => rfl
      | succ i => rfl
  comm := by
    intro q
    rw [HomologicalComplex.id_f, HomologicalComplex.zero_f,
      dNext_eq modelDiskHomotopyComponent (ComplexShape.up_mk q (q + 1) rfl),
      prevD_nat modelDisk modelDisk q modelDiskHomotopyComponent]
    cases q with
    | zero =>
      simp [modelDisk, modelDiskDifferential, modelDiskHomotopyComponent,
        CochainComplex.of_d]
    | succ q =>
      cases q with
      | zero =>
        simp [modelDisk, modelDiskDifferential, modelDiskHomotopyComponent,
          CochainComplex.of_d]
      | succ q =>
        simp only [modelDiskHomotopyComponent, zero_comp, comp_zero, add_zero]
        exact (isZero_zero C).eq_of_src _ _

private def modelComplex : CochainComplex C ℕ := modelJ.cocomplex ⊞ modelDisk
private def modelInclusion : modelJ.cocomplex ⟶ modelComplex := biprod.inl
private def modelProjection : modelComplex ⟶ modelJ.cocomplex := biprod.fst
private def modelAugmentation : (CochainComplex.single₀ C).obj N ⟶ modelComplex :=
  modelJ.ι ≫ modelInclusion

private def modelEquiv : HomotopyEquiv modelJ.cocomplex modelComplex where
  hom := modelInclusion
  inv := modelProjection
  homotopyHomInvId := Homotopy.ofEq (biprod.inl_fst)
  homotopyInvHomId := by
    let hd := (modelDiskContraction.compLeft
      (biprod.snd : modelComplex ⟶ modelDisk)).compRight
      (biprod.inr : modelDisk ⟶ modelComplex)
    have h := (Homotopy.refl (modelProjection ≫ modelInclusion)).add hd
    simpa only [modelProjection, modelInclusion, Category.id_comp, Category.comp_id,
      comp_zero, zero_comp, add_zero, biprod.total] using h.symm

private instance modelAugmentation_quasiIso : QuasiIso modelAugmentation := by
  have hi : QuasiIso modelInclusion := modelEquiv.quasiIso_hom
  letI := hi
  infer_instance

private theorem modelProjection_coaugmentation : modelAugmentation ≫ modelProjection =
    (CochainComplex.single₀ C).map (𝟙 N) ≫ modelJ.ι := by
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [modelAugmentation, modelInclusion, modelProjection, Category.assoc,
    biprod.inl_fst, Category.comp_id]

private theorem modelDiskTerms_acyclic (q n : ℕ) :
    IsZero ((F.rightDerived (n + 1)).obj (modelDisk.X q)) := by
  cases q with
  | zero => exact modelSummand_acyclic n
  | succ q =>
    cases q with
    | zero => exact modelSummand_acyclic n
    | succ q =>
      change IsZero ((F.rightDerived (n + 1)).obj (0 : C))
      exact F.isZero_rightDerived_obj_injective_succ n (0 : C)

private theorem modelTerms_acyclic (q n : ℕ) :
    IsZero ((F.rightDerived (n + 1)).obj (modelComplex.X q)) := by
  rw [IsZero.iff_id_eq_zero]
  let R := F.rightDerived (n + 1)
  have hJ : IsZero (R.obj (modelJ.cocomplex.X q)) := by
    letI : Injective (modelJ.cocomplex.X q) := modelJ.injective q
    exact F.isZero_rightDerived_obj_injective_succ n (modelJ.cocomplex.X q)
  have hD : IsZero (R.obj (modelDisk.X q)) := modelDiskTerms_acyclic q n
  have ht := HomologicalComplex.congr_hom
    (biprod.total (X := modelJ.cocomplex) (Y := modelDisk)) q
  change modelProjection.f q ≫ modelInclusion.f q +
    (biprod.snd : modelComplex ⟶ modelDisk).f q ≫
      (biprod.inr : modelDisk ⟶ modelComplex).f q = 𝟙 (modelComplex.X q) at ht
  have hr := congrArg R.map ht
  rw [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hr
  have hj : R.map (modelInclusion.f q) = 0 := hJ.eq_of_src _ _
  have hd : R.map ((biprod.inr : modelDisk ⟶ modelComplex).f q) = 0 := hD.eq_of_src _ _
  rw [hj, hd, comp_zero, comp_zero, add_zero] at hr
  exact hr.symm

private def modelThirdInclusionAdd : ZMod 3 →+ ZMod 9 :=
  ZMod.lift 3 ⟨3 • Int.castAddHom (ZMod 9), by decide⟩
private def modelThirdInclusion : modelThird ⟶ modelNinth :=
  ModuleCat.ofHom modelThirdInclusionAdd.toIntLinearMap

private theorem modelThirdInclusion_one : modelThirdInclusion.hom (1 : ZMod 3) =
    (3 : ZMod 9) := by
  change modelThirdInclusionAdd (1 : ZMod 3) = (3 : ZMod 9)
  rw [show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) from rfl,
    modelThirdInclusionAdd, ZMod.lift_coe]
  decide

private instance modelThirdInclusion_mono : Mono modelThirdInclusion := by
  apply (ModuleCat.mono_iff_injective _).2
  intro x y h
  change modelThirdInclusionAdd x = modelThirdInclusionAdd y at h
  fin_cases x <;> fin_cases y <;>
    norm_num [modelThirdInclusionAdd, ZMod.lift_coe] at h ⊢

private theorem modelThird_noninjective : ¬ Injective modelThird := by
  intro hinj
  letI := hinj
  let g : modelNinth ⟶ modelThird := Injective.factorThru (𝟙 modelThird) modelThirdInclusion
  have hg : modelThirdInclusion ≫ g = 𝟙 modelThird :=
    Injective.comp_factorThru (𝟙 modelThird) modelThirdInclusion
  have hv := congrArg (fun f : modelThird ⟶ modelThird => f.hom (1 : ZMod 3)) hg
  change g.hom (modelThirdInclusion.hom (1 : ZMod 3)) = 1 at hv
  rw [modelThirdInclusion_one] at hv
  have hz : g.hom (3 : ZMod 9) = 0 := by
    change g.hom ((3 : ℕ) • (1 : ZMod 9)) = 0
    rw [map_nsmul]
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact (by decide : (0 : ZMod 3) ≠ 1) (hz.symm.trans hv)

private def modelDiskActiveIso (q : Fin 2) : modelSummand ≅ modelDisk.X q := by
  fin_cases q <;> exact Iso.refl _

private def modelTermRetraction (q : Fin 2) : Retract modelThird (modelComplex.X q) where
  i := (biprod.inr : modelThird ⟶ modelSummand) ≫ (modelDiskActiveIso q).hom ≫
    (biprod.inr : modelDisk ⟶ modelComplex).f q
  r := (biprod.snd : modelComplex ⟶ modelDisk).f q ≫ (modelDiskActiveIso q).inv ≫
    (biprod.snd : modelSummand ⟶ modelThird)
  retract := by
    have hd := HomologicalComplex.congr_hom
      (biprod.inr_snd (X := modelJ.cocomplex) (Y := modelDisk)) (q : ℕ)
    calc
      _ = (biprod.inr : modelThird ⟶ modelSummand) ≫ (modelDiskActiveIso q).hom ≫
          ((biprod.inr : modelDisk ⟶ modelComplex).f q ≫
            (biprod.snd : modelComplex ⟶ modelDisk).f q) ≫
          (modelDiskActiveIso q).inv ≫ (biprod.snd : modelSummand ⟶ modelThird) := by
        simp only [Category.assoc]
      _ = _ := by
        rw [hd]
        simp only [Category.id_comp, Category.comp_id, ← Category.assoc,
          Iso.hom_inv_id, biprod.inr_snd]

private theorem modelTerm_noninjective (q : Fin 2) : ¬ Injective (modelComplex.X q) := by
  intro h
  letI := h
  exact modelThird_noninjective (modelTermRetraction q).injective

private def modelHalf : AddCircle (1 : ℚ) := ((1 / 2 : ℚ) : AddCircle (1 : ℚ))

private theorem modelHalf_two : (2 : ℕ) • modelHalf = 0 := by
  change (2 : ℕ) • ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0
  rw [← AddCircle.coe_nsmul]
  have h : (2 : ℕ) • (1 / 2 : ℚ) = 1 := by norm_num
  rw [h]
  exact AddCircle.coe_period (1 : ℚ)

private theorem modelHalf_nonzero : modelHalf ≠ 0 := by
  intro h
  have ho := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := 2) (by decide)
  change addOrderOf modelHalf = 2 at ho
  rw [h, addOrderOf_zero] at ho
  norm_num at ho

private def modelHalfInt : ℤ →+ AddCircle (1 : ℚ) where
  toFun z := z • modelHalf
  map_add' := by intro a b; exact add_zsmul modelHalf a b

private def modelHalfAdd : ZMod 2 →+ AddCircle (1 : ℚ) :=
  ZMod.lift 2 ⟨modelHalfInt, by
    change (2 : ℤ) • modelHalf = 0
    simpa only [two_zsmul, two_nsmul] using modelHalf_two⟩

private def modelHalfArrow : N ⟶ modelCircle := ModuleCat.ofHom modelHalfAdd.toIntLinearMap
private def modelDiskProbe : F.obj modelSummand := modelHalfArrow ≫ biprod.inl

private theorem modelHalfArrow_one : modelHalfArrow.hom (1 : ZMod 2) = modelHalf := by
  change modelHalfAdd (1 : ZMod 2) = modelHalf
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl,
    modelHalfAdd, ZMod.lift_coe]
  exact one_zsmul modelHalf

private theorem modelDiskProbe_nonzero : modelDiskProbe ≠ 0 := by
  intro h
  have hf : modelHalfArrow = 0 := by
    have hx := congrArg (fun a : N ⟶ modelSummand => a ≫ (biprod.fst : modelSummand ⟶
      modelCircle)) h
    simpa only [modelDiskProbe, Category.assoc, biprod.inl_fst, Category.comp_id,
      zero_comp] using hx
  have hz := congrArg (fun f : N ⟶ modelCircle => f.hom (1 : ZMod 2)) hf
  exact modelHalf_nonzero (modelHalfArrow_one.symm.trans hz)

private theorem modelMappedDisk_probe : F.map (modelDisk.d 0 1) modelDiskProbe =
    modelDiskProbe := by
  have hd : modelDisk.d 0 1 = 𝟙 modelSummand := by
    simp only [modelDisk, CochainComplex.of_d, modelDiskDifferential]
  rw [hd, CategoryTheory.Functor.map_id]
  rfl

private def modelInjectiveClass := (modelJ.isoRightDerivedObj F 1).hom boundaryClass
private def modelClass := HomologicalComplex.homologyMap
  ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map modelInclusion) 1 modelInjectiveClass

private theorem modelProjection_recovers : HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map modelProjection) 1 modelClass =
    modelInjectiveClass := by
  let R := F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) 1
  have h : R.map modelInclusion ≫ R.map modelProjection = 𝟙 _ :=
    (R.map_comp modelInclusion modelProjection).symm.trans
      ((congrArg R.map (biprod.inl_fst)).trans (R.map_id _))
  exact ConcreteCategory.congr_hom h modelInjectiveClass

private theorem modelClass_nonzero : modelClass ≠ 0 := by
  intro h
  have hc : modelInjectiveClass = 0 := modelProjection_recovers.symm.trans
    ((congrArg (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map modelProjection) 1) h).trans
      (HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map modelProjection) 1).hom.map_zero)
  have hi := ConcreteCategory.congr_hom (modelJ.isoRightDerivedObj F 1).hom_inv_id boundaryClass
  change (modelJ.isoRightDerivedObj F 1).inv modelInjectiveClass = boundaryClass at hi
  rw [hc, (modelJ.isoRightDerivedObj F 1).inv.hom.map_zero] at hi
  exact higher_boundary_nonzero hi.symm

private def modelComparison : (F.rightDerived 1).obj N ≅
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj modelComplex).homology 1 :=
  F.rightDerivedObjIsoHomologyOfAcyclicResolution modelComplex modelAugmentation
    modelTerms_acyclic 1

private theorem modelComparison_value : modelComparison.inv modelClass = boundaryClass := by
  let hp := (F.mapHomotopyEquiv modelEquiv).toHomologyIso 1
  have hpi : IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map modelProjection) 1) := hp.isIso_inv
  letI := hpi
  have h := F.rightDerivedAcyclicComparison_toInjective_of_twoTorsion hN
    modelComplex modelAugmentation modelTerms_acyclic modelJ (𝟙 N) modelProjection
    modelProjection_coaugmentation 1
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  have hv := ConcreteCategory.congr_hom h boundaryClass
  have hb : modelComparison.hom boundaryClass = modelClass :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance (hv.trans modelProjection_recovers.symm)
  have hi := ConcreteCategory.congr_hom modelComparison.hom_inv_id boundaryClass
  change modelComparison.inv (modelComparison.hom boundaryClass) = boundaryClass at hi
  exact (congrArg modelComparison.inv hb).symm.trans hi

example : ¬ Injective (modelComplex.X 0) := modelTerm_noninjective (0 : Fin 2)
example : ¬ Injective (modelComplex.X 1) := modelTerm_noninjective (1 : Fin 2)
example (q n : ℕ) : IsZero ((F.rightDerived (n + 1)).obj (modelComplex.X q)) :=
  modelTerms_acyclic q n
example : QuasiIso modelAugmentation := inferInstance
example : F.map (modelDisk.d 0 1) modelDiskProbe = modelDiskProbe := modelMappedDisk_probe
example : F.map (modelDisk.d 0 1) modelDiskProbe ≠ 0 :=
  fun h => modelDiskProbe_nonzero (modelMappedDisk_probe.symm.trans h)
example : modelClass ≠ 0 := modelClass_nonzero
example : modelComparison.inv modelClass = boundaryClass := modelComparison_value
example : F.augmentedResolutionToRightDerivedHom modelComplex modelAugmentation 1 modelClass =
    boundaryClass := by
  rw [F.augmentedResolutionToRightDerivedHom_eq_retained_inv_of_twoTorsion
    hN modelComplex modelAugmentation modelTerms_acyclic 1]
  exact modelComparison_value


/-! Actual distinct cochain lifts with coherent cohomology action. -/

private def modelTermProbe : F.obj (modelComplex.X 0) :=
  modelDiskProbe ≫ (biprod.inr : modelDisk ⟶ modelComplex).f 0

private theorem modelTermProbe_nonzero : modelTermProbe ≠ 0 := by
  intro h
  have hd := HomologicalComplex.congr_hom
    (biprod.inr_snd (X := modelJ.cocomplex) (Y := modelDisk)) 0
  have hp := congrArg (fun f : N ⟶ modelComplex.X 0 =>
    f ≫ (biprod.snd : modelComplex ⟶ modelDisk).f 0) h
  change (modelDiskProbe ≫ (biprod.inr : modelDisk ⟶ modelComplex).f 0) ≫
      (biprod.snd : modelComplex ⟶ modelDisk).f 0 = 0 at hp
  rw [Category.assoc, hd, Category.comp_id] at hp
  exact modelDiskProbe_nonzero hp

private theorem modelComposite_erases_probe :
    F.map ((modelProjection ≫ modelInclusion).f 0) modelTermProbe = 0 := by
  change (modelDiskProbe ≫ (biprod.inr : modelDisk ⟶ modelComplex).f 0) ≫
    (modelProjection.f 0 ≫ modelInclusion.f 0) = 0
  have hc := HomologicalComplex.congr_hom
    (biprod.inr_fst (X := modelJ.cocomplex) (Y := modelDisk)) 0
  change (biprod.inr : modelDisk ⟶ modelComplex).f 0 ≫ modelProjection.f 0 = 0 at hc
  calc
    _ = modelDiskProbe ≫
        ((biprod.inr : modelDisk ⟶ modelComplex).f 0 ≫ modelProjection.f 0) ≫
        modelInclusion.f 0 := by simp only [Category.assoc]
    _ = 0 := by rw [hc, comp_zero, zero_comp]

private theorem modelComposite_ne_identity : modelProjection ≫ modelInclusion ≠
    𝟙 modelComplex := by
  intro h
  have hv := congrArg (fun f : modelComplex ⟶ modelComplex =>
    F.map (f.f 0) modelTermProbe) h
  have hi : F.map ((𝟙 modelComplex).f 0) modelTermProbe = modelTermProbe := by
    rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id]
    rfl
  rw [modelComposite_erases_probe, hi] at hv
  exact modelTermProbe_nonzero hv.symm

private theorem modelCanonicalLiftComposition (n : ℕ) :
    𝟙 (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj modelComplex).homology n) =
      HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map modelProjection) n ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map modelInclusion) n := by
  have hJ : ∀ q j : ℕ, IsZero ((F.rightDerived (j + 1)).obj (modelJ.cocomplex.X q)) := by
    intro q j
    letI : Injective (modelJ.cocomplex.X q) := modelJ.injective q
    exact F.isZero_rightDerived_obj_injective_succ j (modelJ.cocomplex.X q)
  have hi : modelJ.ι ≫ modelInclusion =
      (CochainComplex.single₀ C).map (𝟙 N) ≫ modelAugmentation := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have hid : modelAugmentation ≫ 𝟙 modelComplex =
      (CochainComplex.single₀ C).map ((𝟙 N) ≫ 𝟙 N) ≫ modelAugmentation := by
    simp only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
  have h := F.rightDerivedAcyclicLift_comp
    modelComplex modelJ.cocomplex modelComplex
    modelAugmentation modelJ.ι modelAugmentation
    modelTerms_acyclic hJ modelTerms_acyclic
    (𝟙 N) (𝟙 N) modelProjection modelInclusion (𝟙 modelComplex)
    modelProjection_coaugmentation hi hid n
  simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using h

example : modelProjection ≫ modelInclusion ≠ 𝟙 modelComplex := modelComposite_ne_identity

example : HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map modelInclusion) 1
      (HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map modelProjection) 1 modelClass) =
    modelClass := by
  have h := ConcreteCategory.congr_hom (modelCanonicalLiftComposition 1) modelClass
  exact h.symm

end MathlibExtTest.AcyclicComparisonTwoTorsion
