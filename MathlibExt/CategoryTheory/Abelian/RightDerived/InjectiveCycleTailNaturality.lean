/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveCycleTail
public import MathlibExt.Algebra.Homology.Embedding.RestrictionHomology

/-!
# Naturality of right-derived computation from an injective cochain tail

A cochain map induces a morphism of the actual signed tail resolutions
by native shift and restriction. Its augmentation square uses the original
cycle map. The positive-degree comparison commutes with that map by the
existing restriction and shift naturality laws and native supplied-resolution
naturality.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {J K : CochainComplex C ℤ}
  [∀ q : ℤ, Injective (J.X q)] [∀ q : ℤ, Injective (K.X q)]

/-- The induced resolution morphism is the restriction of the native
shifted cochain map, with the same fixed cutoff on both complexes. -/
def injectiveResolutionOfExactAboveMap (φ : J ⟶ K) (b : ℤ)
    (hJ : ∀ q : ℤ, b < q → J.ExactAt q)
    (hK : ∀ q : ℤ, b < q → K.ExactAt q) :
    (injectiveResolutionOfExactAbove J b hJ).cocomplex ⟶
      (injectiveResolutionOfExactAbove K b hK).cocomplex :=
  HomologicalComplex.restrictionMap (φ⟦b⟧') ComplexShape.embeddingUpNat

/-- Its components are the original cochain-map components in the
translated degrees. -/
@[simp]
lemma injectiveResolutionOfExactAboveMap_f (φ : J ⟶ K) (b : ℤ)
    (hJ : ∀ q : ℤ, b < q → J.ExactAt q)
    (hK : ∀ q : ℤ, b < q → K.ExactAt q) (n : ℕ) :
    (injectiveResolutionOfExactAboveMap φ b hJ hK).f n =
      φ.f ((n : ℤ) + b) := rfl

/-- The actual induced map intertwines the cycle augmentations in degree
zero with the native cycle map of the original cochain map. -/
@[reassoc]
lemma injectiveResolutionOfExactAboveMap_augmentation (φ : J ⟶ K) (b : ℤ)
    (hJ : ∀ q : ℤ, b < q → J.ExactAt q)
    (hK : ∀ q : ℤ, b < q → K.ExactAt q) :
    (injectiveResolutionOfExactAbove J b hJ).ι.f 0 ≫
        (injectiveResolutionOfExactAboveMap φ b hJ hK).f 0 =
      cyclesMap φ b ≫ (injectiveResolutionOfExactAbove K b hK).ι.f 0 := by
  have he : (injectiveResolutionOfExactAboveMap φ b hJ hK).f 0 ≫
      (K.shiftFunctorObjXIso b 0 b (by simp)).hom =
        (J.shiftFunctorObjXIso b 0 b (by simp)).hom ≫ φ.f b := by
    simpa only [injectiveResolutionOfExactAboveMap_f, shiftFunctorObjXIso] using
      HomologicalComplex.XIsoOfEq_hom_naturality φ (show 0 + b = b by simp)
  apply (cancel_mono (K.shiftFunctorObjXIso b 0 b (by simp)).hom).1
  simp only [Category.assoc]
  rw [he, ← Category.assoc, injectiveResolutionOfExactAbove_ι_f_zero_comp,
    injectiveResolutionOfExactAbove_ι_f_zero_comp, HomologicalComplex.cyclesMap_i]

end CochainComplex

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

-- This is the four-arrow composite used by InjectiveCycleTail. Keeping
-- that expression explicit lets its existing naturality laws apply without
-- exposing or replacing the original module's private implementation.
private def tailComparisonIso (J : CochainComplex C ℤ) (b : ℤ) (k : ℕ) :
    ((F.mapHomologicalComplex (.up ℕ)).obj
      ((J⟦b⟧).restriction ComplexShape.embeddingUpNat)).homology (k + 1) ≅
        ((F.mapHomologicalComplex (.up ℤ)).obj J).homology (b + ((k + 1 : ℕ) : ℤ)) :=
  (HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).mapIso
      ((HomologicalComplex.restrictionFunctorCompMapIso
        ComplexShape.embeddingUpNat F).app (J⟦b⟧)) ≪≫
    ((F.mapHomologicalComplex (.up ℤ)).obj (J⟦b⟧)).restrictionHomologyIso
      ComplexShape.embeddingUpNat k (k + 1) (k + 2) (by simp) (by simp)
      (i' := (k : ℤ)) (j' := ((k + 1 : ℕ) : ℤ)) (k' := ((k + 2 : ℕ) : ℤ))
      rfl rfl rfl (by simp) (by simp [add_assoc]) ≪≫
    (HomologicalComplex.homologyFunctor D (.up ℤ) ((k + 1 : ℕ) : ℤ)).mapIso
      ((F.mapCochainComplexShiftIso b).app J) ≪≫
    ((CochainComplex.ShiftSequence.shiftIso D b ((k + 1 : ℕ) : ℤ)
      (b + ((k + 1 : ℕ) : ℤ)) rfl).app ((F.mapHomologicalComplex (.up ℤ)).obj J))

private lemma tailComparisonIso_naturality {J K : CochainComplex C ℤ}
    (φ : J ⟶ K) (b : ℤ) (k : ℕ) :
    (F.mapHomologicalComplex (.up ℕ) ⋙
        HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map
          (HomologicalComplex.restrictionMap (φ⟦b⟧') ComplexShape.embeddingUpNat) ≫
      (tailComparisonIso F K b k).hom =
        (tailComparisonIso F J b k).hom ≫
          (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D
            (.up ℤ) (b + ((k + 1 : ℕ) : ℤ))).map φ := by
  have h₁ := congrArg (fun f =>
      (HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map f)
    ((HomologicalComplex.restrictionFunctorCompMapIso
      ComplexShape.embeddingUpNat F).hom.naturality (φ⟦b⟧'))
  simp only [Functor.map_comp, Functor.comp_map] at h₁
  have h₂ := HomologicalComplex.restrictionHomologyIso_naturality
    ((F.mapHomologicalComplex (.up ℤ)).map (φ⟦b⟧'))
    ComplexShape.embeddingUpNat k (k + 1) (k + 2) (by simp) (by simp)
    (i' := (k : ℤ)) (j' := ((k + 1 : ℕ) : ℤ)) (k' := ((k + 2 : ℕ) : ℤ))
    rfl rfl rfl (by simp) (by simp [add_assoc])
  have h₃ := congrArg (fun f =>
      (HomologicalComplex.homologyFunctor D (.up ℤ) ((k + 1 : ℕ) : ℤ)).map f)
    ((F.mapCochainComplexShiftIso b).hom.naturality φ)
  simp only [Functor.map_comp, Functor.comp_map] at h₃
  have h₄ := (CochainComplex.ShiftSequence.shiftIso D b ((k + 1 : ℕ) : ℤ)
    (b + ((k + 1 : ℕ) : ℤ)) rfl).hom.naturality
      ((F.mapHomologicalComplex (.up ℤ)).map φ)
  simp only [Functor.comp_map] at h₄
  simp only [tailComparisonIso, Iso.trans_hom, Functor.mapIso_hom,
    Functor.comp_map, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]

variable [HasInjectiveResolutions C]

/-- The positive-degree comparison is natural in cochain maps between
degreewise-injective complexes exact above the same cutoff. Its right
side uses the native cycle map in that cutoff degree. -/
@[reassoc]
lemma mapHomologyIsoRightDerivedCyclesOfExactTail_naturality
    {J K : CochainComplex C ℤ}
    [∀ q : ℤ, Injective (J.X q)] [∀ q : ℤ, Injective (K.X q)]
    (φ : J ⟶ K) (b : ℤ)
    (hJ : ∀ q : ℤ, b < q → J.ExactAt q)
    (hK : ∀ q : ℤ, b < q → K.ExactAt q) (p : ℕ) (hp : 0 < p) :
    (F.mapHomologicalComplex (.up ℤ) ⋙
      HomologicalComplex.homologyFunctor D (.up ℤ) (b + (p : ℤ))).map φ ≫
        (mapHomologyIsoRightDerivedCyclesOfExactTail F K b hK p hp).hom =
      (mapHomologyIsoRightDerivedCyclesOfExactTail F J b hJ p hp).hom ≫
        (F.rightDerived p).map (HomologicalComplex.cyclesMap φ b) := by
  cases p with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hp)
  | succ k =>
      let I := CochainComplex.injectiveResolutionOfExactAbove J b hJ
      let I' := CochainComplex.injectiveResolutionOfExactAbove K b hK
      let ψ := CochainComplex.injectiveResolutionOfExactAboveMap φ b hJ hK
      have hI := InjectiveResolution.isoRightDerivedObj_inv_naturality
        (HomologicalComplex.cyclesMap φ b) I I' ψ
        (CochainComplex.injectiveResolutionOfExactAboveMap_augmentation φ b hJ hK)
        F (k + 1)
      have ht := tailComparisonIso_naturality F φ b k
      have htinv : (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor
          D (.up ℤ) (b + ((k + 1 : ℕ) : ℤ))).map φ ≫
            (tailComparisonIso F K b k).inv =
          (tailComparisonIso F J b k).inv ≫
            (F.mapHomologicalComplex (.up ℕ) ⋙
              HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map ψ := by
        apply (cancel_mono (tailComparisonIso F K b k).hom).1
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [ht]
        simp only [Iso.inv_hom_id_assoc]
      change (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor
        D (.up ℤ) (b + ((k + 1 : ℕ) : ℤ))).map φ ≫
          (tailComparisonIso F K b k).inv ≫ (I'.isoRightDerivedObj F (k + 1)).inv =
        (tailComparisonIso F J b k).inv ≫ (I.isoRightDerivedObj F (k + 1)).inv ≫
          (F.rightDerived (k + 1)).map (HomologicalComplex.cyclesMap φ b)
      rw [reassoc_of% htinv, hI]

end CategoryTheory.Functor
