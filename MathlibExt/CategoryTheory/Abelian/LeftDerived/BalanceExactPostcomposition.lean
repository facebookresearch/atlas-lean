/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.BifunctorPartialExactness
public import MathlibExt.CategoryTheory.Abelian.RightDerived.BalanceDegreeZeroUnits
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ExactPostcomposition
public import MathlibExt.Algebra.Homology.FirstQuadrantTotalMap
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ProjectiveBifunctorReaderPostcomposition

/-!
# Exact target postcomposition of the balance comparison

The native partial left-derived composition comparisons and the existing
balanced comparison form a commuting square under an exact additive target
functor. The proof transports the original common total and both original
augmentation maps, then cancels its first computing reader.

Every comparison is the existing canonical one. In particular, the native
composition comparisons retain their original degree-zero units and
functor-variable naturality, and the two balance comparisons retain their
original total readers and units.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u₁ v₁ u₂ v₂ uE vE uE' vE'

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasProjectiveResolutions C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasProjectiveResolutions C₂]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {E' : Type uE'} [Category.{vE'} E'] [Abelian E']
  (F : C₁ ⥤ C₂ ⥤ E) [F.Additive] [∀ X : C₁, (F.obj X).Additive]
  [ProjectivePartialExact F]
  (H : E ⥤ E') [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Exact target postcomposition commutes with the existing canonical
balance comparison through the original partial-derived composition maps. -/
theorem leftDerivedBalanceObjectIso_exact_postcomposition (X : C₁) (Y : C₂) (n : ℕ) :
    ((F.flip.obj Y).leftDerivedCompIsoOfPreservesHomology H n).hom.app X ≫
      (leftDerivedBalanceObjectIso (F ⋙ (whiskeringRight C₂ E E').obj H) X Y n).hom =
        H.map (leftDerivedBalanceObjectIso F X Y n).hom ≫
          ((F.obj X).leftDerivedCompIsoOfPreservesHomology H n).hom.app Y := by
  let FH := F ⋙ (whiskeringRight C₂ E E').obj H
  let P := projectiveResolution X
  let Q := projectiveResolution Y
  let B := projectiveResolutionBifunctorBicomplex F P Q
  let t : (H.mapHomologicalComplex (.down ℕ)).obj (projectiveResolutionBifunctorTotal F P Q) ≅
      projectiveResolutionBifunctorTotal FH P Q :=
    HomologicalComplex₂.firstQuadrantMapTotalIso H B
  let q : H.obj ((projectiveResolutionBifunctorTotal F P Q).homology n) ≅
      (projectiveResolutionBifunctorTotal FH P Q).homology n :=
    ((mapHomologyFunctorIso n H).app (projectiveResolutionBifunctorTotal F P Q)).symm ≪≫
      homologyMapIso t n
  have hr : H.map (projectiveBifunctorFirstDerivedReader F P Q n).hom ≫
      ((F.flip.obj Y).leftDerivedCompIsoOfPreservesHomology H n).hom.app X =
        q.hom ≫ (projectiveBifunctorFirstDerivedReader FH P Q n).hom := by
    simpa only [q, Iso.trans_hom, Iso.symm_hom, homologyMapIso,
      Functor.mapIso_hom, Category.assoc] using
        projectiveBifunctorFirstDerivedReader_exact_postcomposition F H X Y n
  have hl : H.map (projectiveBifunctorSecondDerivedReader F P Q n).hom ≫
      ((F.obj X).leftDerivedCompIsoOfPreservesHomology H n).hom.app Y =
        q.hom ≫ (projectiveBifunctorSecondDerivedReader FH P Q n).hom := by
    simpa only [q, Iso.trans_hom, Iso.symm_hom, homologyMapIso,
      Functor.mapIso_hom, Category.assoc] using
        projectiveBifunctorSecondDerivedReader_exact_postcomposition F H X Y n
  change ((F.flip.obj Y).leftDerivedCompIsoOfPreservesHomology H n).hom.app X ≫
      (projectiveBifunctorLeftDerivedBalanceIso FH P Q n).hom =
    H.map (projectiveBifunctorLeftDerivedBalanceIso F P Q n).hom ≫
      ((F.obj X).leftDerivedCompIsoOfPreservesHomology H n).hom.app Y
  apply (cancel_epi (H.map (projectiveBifunctorFirstDerivedReader F P Q n).hom)).mp
  calc
    _ = q.hom ≫ (projectiveBifunctorSecondDerivedReader FH P Q n).hom := by
      rw [← Category.assoc, hr, Category.assoc, projectiveBifunctorLeftDerivedBalanceIso_reader]
    _ = H.map (projectiveBifunctorSecondDerivedReader F P Q n).hom ≫
        ((F.obj X).leftDerivedCompIsoOfPreservesHomology H n).hom.app Y := hl.symm
    _ = _ := by
      rw [← projectiveBifunctorLeftDerivedBalanceIso_reader F P Q n, H.map_comp]
      simp only [Category.assoc]

end CategoryTheory.Functor
