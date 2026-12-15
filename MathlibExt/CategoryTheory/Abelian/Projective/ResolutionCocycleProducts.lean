/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-!
# Higher Yoneda products from actual projective-resolution cocycles

A cocycle between two native projective resolutions determines an Ext
class by the original target augmentation. Composing it with a cocycle
representing a second Ext class gives the native Yoneda product. The
augmentation square is proved in the localized category from the two
native projective-resolution comparisons.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Localization
open CochainComplex CochainComplex.HomComplex

universe w u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {X Y Z : C}

/-- Read an actual cocycle of resolutions through the original target augmentation. -/
def extOfResolutionCocycle (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (n : ℕ) (γ : Cocycle P.cochainComplex Q.cochainComplex (n : ℤ)) : Ext.{w} X Y n :=
  P.extEquivCohomologyClass.symm (CohomologyClass.mk (γ.postcomp Q.π'))

/-- The native reader retains exactly the original augmented cocycle. -/
theorem extOfResolutionCocycle_cohomologyClass (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (n : ℕ)
    (γ : Cocycle P.cochainComplex Q.cochainComplex (n : ℤ)) :
    P.extEquivCohomologyClass (P.extOfResolutionCocycle Q n γ) =
      CohomologyClass.mk (γ.postcomp Q.π') :=
  P.extEquivCohomologyClass.apply_symm_apply _

private abbrev QIso : MorphismProperty (CochainComplex C ℤ) :=
  HomologicalComplex.quasiIso C (.up ℤ)

private theorem small_source (P : ProjectiveResolution X) (Y : C) :
    HasSmallLocalizedShiftedHom.{w} QIso ℤ P.cochainComplex
      ((CochainComplex.singleFunctor C 0).obj Y) := by
  apply (hasSmallLocalizedShiftedHom_iff_source (W := QIso) (M := ℤ)
    P.π' (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)
    ((CochainComplex.singleFunctor C 0).obj Y)).2
  exact (inferInstance : HasExt.{w} C) X Y

private theorem small_pair (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    HasSmallLocalizedShiftedHom.{w} QIso ℤ P.cochainComplex Q.cochainComplex := by
  apply (hasSmallLocalizedShiftedHom_iff_target (W := QIso) (M := ℤ)
    (X := P.cochainComplex) Q.π'
    (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)).2
  exact small_source P Y

private theorem localized_cocycle_comp {K L M : CochainComplex C ℤ}
    [HasSmallLocalizedShiftedHom.{w} QIso ℤ K L]
    [HasSmallLocalizedShiftedHom.{w} QIso ℤ L M]
    [HasSmallLocalizedShiftedHom.{w} QIso ℤ K M]
    [HasSmallLocalizedShiftedHom.{w} QIso ℤ M M]
    {a b c : ℤ} (γ : Cocycle K L a) (ξ : Cocycle L M b) (h : a + b = c) :
    (CohomologyClass.mk γ).toSmallShiftedHom.comp
        (CohomologyClass.mk ξ).toSmallShiftedHom (by omega) =
      (CohomologyClass.mk (γ.comp ξ h)).toSmallShiftedHom := by
  letI := HasDerivedCategory.standard C
  apply (SmallShiftedHom.equiv QIso DerivedCategory.Q).injective
  rw [SmallShiftedHom.equiv_comp, CohomologyClass.equiv_toSmallShiftedHom_mk,
    CohomologyClass.equiv_toSmallShiftedHom_mk, ← ShiftedHom.map_comp,
    Cocycle.shiftedHomComp_equivHomShift_symm, Equiv.apply_symm_apply,
    CohomologyClass.equiv_toSmallShiftedHom_mk]

private theorem localized_cocycle_postcomp {K L M : CochainComplex C ℤ}
    [HasSmallLocalizedShiftedHom.{w} QIso ℤ K L]
    [HasSmallLocalizedShiftedHom.{w} QIso ℤ L M]
    [HasSmallLocalizedShiftedHom.{w} QIso ℤ K M]
    [HasSmallLocalizedShiftedHom.{w} QIso ℤ M M]
    {n : ℤ} (γ : Cocycle K L n) (f : L ⟶ M) :
    (CohomologyClass.mk (γ.postcomp f)).toSmallShiftedHom =
      (CohomologyClass.mk γ).toSmallShiftedHom.comp
        (SmallShiftedHom.mk₀ QIso 0 rfl f) (by omega) := by
  letI := HasDerivedCategory.standard C
  apply (SmallShiftedHom.equiv QIso DerivedCategory.Q).injective
  rw [CohomologyClass.equiv_toSmallShiftedHom_mk, SmallShiftedHom.equiv_comp,
    CohomologyClass.equiv_toSmallShiftedHom_mk, SmallShiftedHom.equiv_mk₀,
    Cocycle.equivHomShift_symm_postcomp,
    ← ShiftedHom.comp_mk₀ _ 0 rfl f, ShiftedHom.map_comp, ShiftedHom.map_mk₀]

private theorem extClass_toSmallShiftedHom (P : ProjectiveResolution X) (Y : C)
    [HasSmallLocalizedShiftedHom.{w} QIso ℤ P.cochainComplex
      ((CochainComplex.singleFunctor C 0).obj X)]
    [HasSmallLocalizedShiftedHom.{w} QIso ℤ P.cochainComplex
      ((CochainComplex.singleFunctor C 0).obj Y)]
    (n : ℕ) (α : Ext.{w} X Y n) :
    (P.extEquivCohomologyClass α).toSmallShiftedHom =
      (SmallShiftedHom.mk₀ QIso 0 rfl P.π').comp α (by omega) := by
  exact (CohomologyClass.equivOfIsKProjective
    (K := P.cochainComplex) (L := (CochainComplex.singleFunctor C 0).obj Y)
    (n := (n : ℤ))).apply_symm_apply _

/-- Actual cocycle composition gives the native higher Yoneda product. -/
theorem extOfResolutionCocycle_comp (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (p q : ℕ)
    (γ : Cocycle P.cochainComplex Q.cochainComplex (p : ℤ))
    (ξ : Cocycle Q.cochainComplex ((CochainComplex.singleFunctor C 0).obj Z) (q : ℤ)) :
    (P.extOfResolutionCocycle Q p γ).comp
        (Q.extEquivCohomologyClass.symm (CohomologyClass.mk ξ)) rfl =
      P.extEquivCohomologyClass.symm
        (CohomologyClass.mk (γ.comp ξ (by omega))) := by
  letI : HasSmallLocalizedShiftedHom.{w} QIso ℤ P.cochainComplex Q.cochainComplex :=
    small_pair P Q
  letI : HasSmallLocalizedShiftedHom.{w} QIso ℤ P.cochainComplex
      ((CochainComplex.singleFunctor C 0).obj X) := small_source P X
  letI : HasSmallLocalizedShiftedHom.{w} QIso ℤ P.cochainComplex
      ((CochainComplex.singleFunctor C 0).obj Y) := small_source P Y
  letI : HasSmallLocalizedShiftedHom.{w} QIso ℤ P.cochainComplex
      ((CochainComplex.singleFunctor C 0).obj Z) := small_source P Z
  letI : HasSmallLocalizedShiftedHom.{w} QIso ℤ Q.cochainComplex
      ((CochainComplex.singleFunctor C 0).obj Y) := small_source Q Y
  letI : HasSmallLocalizedShiftedHom.{w} QIso ℤ Q.cochainComplex
      ((CochainComplex.singleFunctor C 0).obj Z) := small_source Q Z
  let α := P.extOfResolutionCocycle Q p γ
  let β := Q.extEquivCohomologyClass.symm (CohomologyClass.mk ξ)
  let a : SmallShiftedHom.{w} QIso P.cochainComplex Q.cochainComplex (p : ℤ) :=
    (CohomologyClass.mk γ).toSmallShiftedHom
  let b : SmallShiftedHom.{w} QIso P.cochainComplex
      ((CochainComplex.singleFunctor C 0).obj X) 0 :=
    SmallShiftedHom.mk₀ QIso 0 rfl P.π'
  let c : SmallShiftedHom.{w} QIso Q.cochainComplex
      ((CochainComplex.singleFunctor C 0).obj Y) 0 :=
    SmallShiftedHom.mk₀ QIso 0 rfl Q.π'
  have hα : b.comp α (by omega) = a.comp c (by omega) := by
    rw [← extClass_toSmallShiftedHom P Y p α,
      extOfResolutionCocycle_cohomologyClass]
    exact localized_cocycle_postcomp γ Q.π'
  have hβ : c.comp β (by omega) = (CohomologyClass.mk ξ).toSmallShiftedHom := by
    simpa only [c, β, Equiv.apply_symm_apply] using
      (extClass_toSmallShiftedHom Q Z q β).symm
  apply P.extEquivCohomologyClass.injective
  apply (CohomologyClass.equivOfIsKProjective
    (K := P.cochainComplex) (L := (CochainComplex.singleFunctor C 0).obj Z)
    (n := (p + q : ℕ))).injective
  change (P.extEquivCohomologyClass (α.comp β rfl)).toSmallShiftedHom = _
  rw [extClass_toSmallShiftedHom P Z (p + q)]
  change b.comp (α.comp β rfl) (by omega) = _
  calc
    _ = (b.comp α (by omega)).comp β (by omega) :=
      (SmallShiftedHom.comp_assoc _ _ _ (by omega) (by omega) (by omega)).symm
    _ = (a.comp c (by omega)).comp β (by omega) := by rw [hα]
    _ = a.comp (c.comp β (by omega)) (by omega) :=
      SmallShiftedHom.comp_assoc _ _ _ (by omega) (by omega) (by omega)
    _ = a.comp (CohomologyClass.mk ξ).toSmallShiftedHom (by omega) := by rw [hβ]
    _ = (CohomologyClass.mk (γ.comp ξ (by omega))).toSmallShiftedHom :=
      localized_cocycle_comp γ ξ (by omega)

/-- Reading a composite of two actual resolution cocycles preserves their higher product. -/
theorem extOfResolutionCocycle_comp_lifts (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (S : ProjectiveResolution Z) (p q : ℕ)
    (γ : Cocycle P.cochainComplex Q.cochainComplex (p : ℤ))
    (ξ : Cocycle Q.cochainComplex S.cochainComplex (q : ℤ)) :
    (P.extOfResolutionCocycle Q p γ).comp (Q.extOfResolutionCocycle S q ξ) rfl =
      P.extOfResolutionCocycle S (p + q) (γ.comp ξ (by omega)) := by
  have h : γ.comp (ξ.postcomp S.π') (by omega) =
      (γ.comp ξ (by omega)).postcomp S.π' := by
    apply Subtype.ext
    exact (Cochain.comp_assoc_of_third_is_zero_cochain
      (γ : Cochain _ _ _) (ξ : Cochain _ _ _) (Cochain.ofHom S.π') (by omega)).symm
  change (P.extOfResolutionCocycle Q p γ).comp
    (Q.extEquivCohomologyClass.symm (CohomologyClass.mk (ξ.postcomp S.π'))) rfl = _
  rw [extOfResolutionCocycle_comp P Q p q γ (ξ.postcomp S.π'), h]
  rfl

end CategoryTheory.ProjectiveResolution
