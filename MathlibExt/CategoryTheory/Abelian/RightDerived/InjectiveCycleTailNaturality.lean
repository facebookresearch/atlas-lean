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
    change φ.f (0 + b) ≫ (K.XIsoOfEq (zero_add b)).hom =
      (J.XIsoOfEq (zero_add b)).hom ≫ φ.f b
    exact HomologicalComplex.XIsoOfEq_hom_naturality φ (zero_add b)
  have hj : ((injectiveResolutionOfExactAbove J b hJ).ι.f 0 ≫
      (J.shiftFunctorObjXIso b 0 b (by simp)).hom) ≫ φ.f b =
      J.iCycles b ≫ φ.f b :=
    congrArg (fun a : J.cycles b ⟶ J.X b => a ≫ φ.f b)
      (injectiveResolutionOfExactAbove_ι_f_zero_comp J b hJ)
  apply (cancel_mono (K.shiftFunctorObjXIso b 0 b (by simp)).hom).1
  let uJ := (injectiveResolutionOfExactAbove J b hJ).ι.f 0
  let uK := (injectiveResolutionOfExactAbove K b hK).ι.f 0
  let ψ := (injectiveResolutionOfExactAboveMap φ b hJ hK).f 0
  let sJ := (J.shiftFunctorObjXIso b 0 b (by simp)).hom
  let sK := (K.shiftFunctorObjXIso b 0 b (by simp)).hom
  let c := cyclesMap φ b
  have htail : c ≫ K.iCycles b = (c ≫ uK) ≫ sK :=
    (congrArg (fun a ↦ c ≫ a)
      (injectiveResolutionOfExactAbove_ι_f_zero_comp K b hK).symm).trans
        (Category.assoc c uK sK).symm
  change (uJ ≫ ψ) ≫ sK = (c ≫ uK) ≫ sK
  exact (Category.assoc uJ ψ sK).trans
    ((congrArg (fun a ↦ uJ ≫ a) he).trans
      ((Category.assoc uJ sJ (φ.f b)).symm.trans
        (hj.trans ((HomologicalComplex.cyclesMap_i φ b).symm.trans htail))))

end CochainComplex

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

-- This is the four-arrow composite used by InjectiveCycleTail. Keeping
-- that expression explicit lets its existing naturality laws apply without
-- exposing or replacing the original module's private implementation.
private abbrev tailComparisonIso (J : CochainComplex C ℤ) (b : ℤ) (k : ℕ) :
    ((F.mapHomologicalComplex (.up ℕ)).obj
      ((J⟦b⟧).restriction ComplexShape.embeddingUpNat)).homology (k + 1) ≅
        ((F.mapHomologicalComplex (.up ℤ)).obj J).homology (b + ((k + 1 : ℕ) : ℤ)) :=
  mapTranslatedTailHomologyIso F J b k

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
  change (HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map
      ((F.mapHomologicalComplex (.up ℕ)).map
        (HomologicalComplex.restrictionMap (φ⟦b⟧') ComplexShape.embeddingUpNat)) ≫
      (HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map
        ((HomologicalComplex.restrictionFunctorCompMapIso
          ComplexShape.embeddingUpNat F).hom.app (K⟦b⟧)) =
    (HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map
        ((HomologicalComplex.restrictionFunctorCompMapIso
          ComplexShape.embeddingUpNat F).hom.app (J⟦b⟧)) ≫
      (HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map
        (HomologicalComplex.restrictionMap
          ((F.mapHomologicalComplex (.up ℤ)).map (φ⟦b⟧'))
          ComplexShape.embeddingUpNat) at h₁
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
  let Hn := HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)
  let Hz := HomologicalComplex.homologyFunctor D (.up ℤ) ((k + 1 : ℕ) : ℤ)
  let Ht := HomologicalComplex.homologyFunctor D (.up ℤ) (b + ((k + 1 : ℕ) : ℤ))
  let a₁ := Hn.map ((HomologicalComplex.restrictionFunctorCompMapIso
    ComplexShape.embeddingUpNat F).hom.app (J⟦b⟧))
  let b₁ := Hn.map ((HomologicalComplex.restrictionFunctorCompMapIso
    ComplexShape.embeddingUpNat F).hom.app (K⟦b⟧))
  let a₂ := (((F.mapHomologicalComplex (.up ℤ)).obj (J⟦b⟧)).restrictionHomologyIso
    ComplexShape.embeddingUpNat k (k + 1) (k + 2) (by simp) (by simp)
    (i' := (k : ℤ)) (j' := ((k + 1 : ℕ) : ℤ)) (k' := ((k + 2 : ℕ) : ℤ))
    rfl rfl rfl (by simp) (by simp [add_assoc])).hom
  let b₂ := (((F.mapHomologicalComplex (.up ℤ)).obj (K⟦b⟧)).restrictionHomologyIso
    ComplexShape.embeddingUpNat k (k + 1) (k + 2) (by simp) (by simp)
    (i' := (k : ℤ)) (j' := ((k + 1 : ℕ) : ℤ)) (k' := ((k + 2 : ℕ) : ℤ))
    rfl rfl rfl (by simp) (by simp [add_assoc])).hom
  let a₃ := Hz.map ((F.mapCochainComplexShiftIso b).hom.app J)
  let b₃ := Hz.map ((F.mapCochainComplexShiftIso b).hom.app K)
  let a₄ := (CochainComplex.ShiftSequence.shiftIso D b ((k + 1 : ℕ) : ℤ)
    (b + ((k + 1 : ℕ) : ℤ)) rfl).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj J)
  let b₄ := (CochainComplex.ShiftSequence.shiftIso D b ((k + 1 : ℕ) : ℤ)
    (b + ((k + 1 : ℕ) : ℤ)) rfl).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K)
  let v₀ := Hn.map ((F.mapHomologicalComplex (.up ℕ)).map
    (HomologicalComplex.restrictionMap (φ⟦b⟧') ComplexShape.embeddingUpNat))
  let v₁ := Hn.map (HomologicalComplex.restrictionMap
    ((F.mapHomologicalComplex (.up ℤ)).map (φ⟦b⟧')) ComplexShape.embeddingUpNat)
  let v₂ := Hz.map ((F.mapHomologicalComplex (.up ℤ)).map (φ⟦b⟧'))
  let v₃ := Hz.map (((F.mapHomologicalComplex (.up ℤ)).map φ)⟦b⟧')
  let v₄ := Ht.map ((F.mapHomologicalComplex (.up ℤ)).map φ)
  have sq₁ : CommSq v₀ a₁ b₁ v₁ := ⟨h₁⟩
  have sq₂ : CommSq v₁ a₂ b₂ v₂ := ⟨h₂⟩
  have sq₃ : CommSq v₂ a₃ b₃ v₃ := ⟨h₃⟩
  have sq₄ : CommSq v₃ a₄ b₄ v₄ := ⟨h₄⟩
  change v₀ ≫ (b₁ ≫ b₂ ≫ b₃ ≫ b₄) = (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ v₄
  exact (sq₁.vert_comp (sq₂.vert_comp (sq₃.vert_comp sq₄))).w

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
      have htψ : (F.mapHomologicalComplex (.up ℕ) ⋙
          HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map ψ ≫
          (tailComparisonIso F K b k).hom =
        (tailComparisonIso F J b k).hom ≫
          (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor
            D (.up ℤ) (b + ((k + 1 : ℕ) : ℤ))).map φ := by
        change (F.mapHomologicalComplex (.up ℕ) ⋙
          HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map
            (HomologicalComplex.restrictionMap (φ⟦b⟧') ComplexShape.embeddingUpNat) ≫
            (tailComparisonIso F K b k).hom = _
        exact ht
      have htinv : (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor
          D (.up ℤ) (b + ((k + 1 : ℕ) : ℤ))).map φ ≫
            (tailComparisonIso F K b k).inv =
          (tailComparisonIso F J b k).inv ≫
            (F.mapHomologicalComplex (.up ℕ) ⋙
              HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map ψ := by
        apply (cancel_mono (tailComparisonIso F K b k).hom).1
        calc
          ((F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor
              D (.up ℤ) (b + ((k + 1 : ℕ) : ℤ))).map φ ≫
              (tailComparisonIso F K b k).inv) ≫ (tailComparisonIso F K b k).hom =
              (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor
                D (.up ℤ) (b + ((k + 1 : ℕ) : ℤ))).map φ := by
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          _ = (tailComparisonIso F J b k).inv ≫
              ((tailComparisonIso F J b k).hom ≫
                (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor
                  D (.up ℤ) (b + ((k + 1 : ℕ) : ℤ))).map φ) := by
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          _ = (tailComparisonIso F J b k).inv ≫
              ((F.mapHomologicalComplex (.up ℕ) ⋙
                HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map ψ ≫
                  (tailComparisonIso F K b k).hom) :=
            congrArg (fun a ↦ (tailComparisonIso F J b k).inv ≫ a) htψ.symm
          _ = ((tailComparisonIso F J b k).inv ≫
              (F.mapHomologicalComplex (.up ℕ) ⋙
                HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map ψ) ≫
              (tailComparisonIso F K b k).hom := (Category.assoc _ _ _).symm
      have hprojJ : ((mapTranslatedTailHomologyIso F J b k).symm ≪≫
          (I.isoRightDerivedObj F (k + 1)).symm).hom =
          (tailComparisonIso F J b k).inv ≫ (I.isoRightDerivedObj F (k + 1)).inv := by
        exact (Iso.trans_hom (mapTranslatedTailHomologyIso F J b k).symm
          (I.isoRightDerivedObj F (k + 1)).symm).trans
            (congrArg₂ (fun a b ↦ a ≫ b)
              (Iso.symm_hom (mapTranslatedTailHomologyIso F J b k))
              (Iso.symm_hom (I.isoRightDerivedObj F (k + 1))))
      have hprojK : ((mapTranslatedTailHomologyIso F K b k).symm ≪≫
          (I'.isoRightDerivedObj F (k + 1)).symm).hom =
          (tailComparisonIso F K b k).inv ≫ (I'.isoRightDerivedObj F (k + 1)).inv := by
        exact (Iso.trans_hom (mapTranslatedTailHomologyIso F K b k).symm
          (I'.isoRightDerivedObj F (k + 1)).symm).trans
            (congrArg₂ (fun a b ↦ a ≫ b)
              (Iso.symm_hom (mapTranslatedTailHomologyIso F K b k))
              (Iso.symm_hom (I'.isoRightDerivedObj F (k + 1))))
      simp only [mapHomologyIsoRightDerivedCyclesOfExactTail, Nat.casesAuxOn]
      erw [hprojK, hprojJ]
      let M := (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor
        D (.up ℤ) (b + ((k + 1 : ℕ) : ℤ))).map φ
      let N := (F.mapHomologicalComplex (.up ℕ) ⋙
        HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map ψ
      exact (Category.assoc M (tailComparisonIso F K b k).inv
        (I'.isoRightDerivedObj F (k + 1)).inv).symm.trans
          ((congrArg (fun a ↦ a ≫ (I'.isoRightDerivedObj F (k + 1)).inv) htinv).trans
            ((Category.assoc (tailComparisonIso F J b k).inv N
              (I'.isoRightDerivedObj F (k + 1)).inv).trans
                (congrArg (fun a ↦ (tailComparisonIso F J b k).inv ≫ a) hI.symm)))

end CategoryTheory.Functor
