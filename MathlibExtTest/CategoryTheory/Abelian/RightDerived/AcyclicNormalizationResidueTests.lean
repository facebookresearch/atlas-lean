/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ComputedAcyclicNormalization
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SignedBoundaryCompatibility
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Residue classes under the injective acyclic comparison

The residue one in ZMod 6 has a nonzero image in an actual injective resolution. Native
injectivity earns acyclicity of every resolution term. The normalized acyclic comparison
and the augmented map back to right-derived cohomology preserve its degree-zero coefficient.
On the original nonzero coefficient object, the degree-one triangular normalization sends
one to five; its inverse recovers one. No comparison or vanishing result is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.RightAcyclicNormalizationResidue

private abbrev C := ModuleCat.{0} ℤ
private abbrev N : C := ModuleCat.of ℤ (ZMod 6)
private abbrev F : C ⥤ C := 𝟭 C
private def I : InjectiveResolution N := InjectiveResolution.of N
private def hI : ∀ q n : ℕ, IsZero ((F.rightDerived (n + 1)).obj (I.cocomplex.X q)) :=
  InjectiveResolution.normalizationInjectiveTerms_acyclic I F

private def unitInResolution : I.cocomplex.X 0 := (I.ι.f 0).hom (1 : ZMod 6)

example : unitInResolution ≠ 0 := by
  intro h
  have hi : Function.Injective (I.ι.f 0).hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hz : (I.ι.f 0).hom (1 : ZMod 6) = (I.ι.f 0).hom 0 :=
    h.trans (I.ι.f 0).hom.map_zero.symm
  exact (by decide : (1 : ZMod 6) ≠ 0) (hi hz)

private def zeroIso : (F.rightDerived 0).obj N ≅ N :=
  (Functor.rightDerivedZeroIsoSelf F).app N
private def derivedUnit : (F.rightDerived 0).obj N := zeroIso.inv.hom (1 : ZMod 6)
private def corrected : (F.rightDerived 0).obj N ≅
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology 0 :=
  F.rightDerivedNormalizedAcyclicComparison I.cocomplex I.ι hI 0
private def augmented : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology 0
    ⟶ (F.rightDerived 0).obj N := F.augmentedResolutionToRightDerivedHom I.cocomplex I.ι 0
private def homologyUnit : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology
  0 :=
  corrected.hom.hom derivedUnit
private def detector := augmented ≫ zeroIso.hom

private theorem augmented_inverse : augmented = corrected.inv :=
  F.augmentedResolutionToRightDerivedHom_eq_normalized_inv I.cocomplex I.ι hI 0

private theorem unit_value : detector.hom homologyUnit = (1 : ZMod 6) := by
  have h : corrected.hom ≫ detector = zeroIso.hom := by
    calc
      _ = corrected.hom ≫ (augmented ≫ zeroIso.hom) := rfl
      _ = corrected.hom ≫ (corrected.inv ≫ zeroIso.hom) :=
        congrArg (fun f => corrected.hom ≫ (f ≫ zeroIso.hom)) augmented_inverse
      _ = zeroIso.hom := corrected.hom_inv_id_assoc zeroIso.hom
  have hv := congrArg (fun f : (F.rightDerived 0).obj N ⟶ N => f.hom derivedUnit) h
  exact hv.trans (ModuleCat.hom_inv_apply zeroIso (1 : ZMod 6))

example : detector.hom homologyUnit = (1 : ZMod 6) := unit_value

example : homologyUnit ≠ 0 := by
  intro h
  have hz : detector.hom homologyUnit = 0 := (congrArg detector.hom h).trans detector.hom.map_zero
  exact (by decide : (1 : ZMod 6) ≠ 0) (unit_value.symm.trans hz)

example : IsIso augmented :=
  F.isIso_augmentedResolutionToRightDerivedHom_of_acyclic I.cocomplex I.ι hI 0

private def signIso : N ≅ N := ProjectiveResolution.acyclicResolutionNormalizationIso N 1

private theorem sign_one : ProjectiveResolution.acyclicResolutionNormalizationSign 1 = -1 :=
  ProjectiveResolution.acyclicResolutionNormalizationSign_one

example : signIso.hom.hom (1 : ZMod 6) = (5 : ZMod 6) := by
  change ProjectiveResolution.acyclicResolutionNormalizationSign 1 • (1 : ZMod 6) = 5
  rw [sign_one, neg_one_zsmul]
  decide

example : signIso.inv.hom (5 : ZMod 6) = (1 : ZMod 6) := by
  change ProjectiveResolution.acyclicResolutionNormalizationSign 1 • (5 : ZMod 6) = 1
  rw [sign_one, neg_one_zsmul]
  decide

example :
    (F.rightDerivedObjIsoHomologyOfAcyclicResolution I.cocomplex I.ι hI 1).hom =
      -(I.isoRightDerivedObj F 1).hom := by
  simpa only [sign_one, neg_one_zsmul] using
    InjectiveResolution.normalizationAcyclicInjective_hom I F hI 1

end MathlibExtTest.RightAcyclicNormalizationResidue
