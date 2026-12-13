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
# Coefficient naturality for injective cochain-tail computation

A natural transformation between additive functors acts on the original
mapped complex, its signed restricted tail, and the ordinary right-derived
functor of the actual cycle object. These actions commute with the existing
positive-degree comparison. The derived action is computed using the same
supplied tail resolution and the native right-derived transformation formula.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

-- The internal expression is exactly the existing four-arrow comparison;
-- no shift, restriction, or injective-resolution construction is replaced.
private abbrev tailCoefficientComparisonIso (F : C ⥤ D) [F.Additive]
    (J : CochainComplex C ℤ) (b : ℤ) (k : ℕ) :
    ((F.mapHomologicalComplex (.up ℕ)).obj
      ((J⟦b⟧).restriction ComplexShape.embeddingUpNat)).homology (k + 1) ≅
        ((F.mapHomologicalComplex (.up ℤ)).obj J).homology (b + ((k + 1 : ℕ) : ℤ)) :=
  mapTranslatedTailHomologyIso F J b k

private lemma tailCoefficientComparisonIso_naturality (α : F ⟶ G)
    (J : CochainComplex C ℤ) (b : ℤ) (k : ℕ) :
    (HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map
        ((α.mapHomologicalComplex (.up ℕ)).app
          ((J⟦b⟧).restriction ComplexShape.embeddingUpNat)) ≫
      (tailCoefficientComparisonIso G J b k).hom =
        (tailCoefficientComparisonIso F J b k).hom ≫
          (HomologicalComplex.homologyFunctor D (.up ℤ)
            (b + ((k + 1 : ℕ) : ℤ))).map
              ((α.mapHomologicalComplex (.up ℤ)).app J) := by
  have hRestr : (α.mapHomologicalComplex (.up ℕ)).app
      ((J⟦b⟧).restriction ComplexShape.embeddingUpNat) ≫
        (HomologicalComplex.restrictionFunctorCompMapIso
          ComplexShape.embeddingUpNat G).hom.app (J⟦b⟧) =
      (HomologicalComplex.restrictionFunctorCompMapIso
        ComplexShape.embeddingUpNat F).hom.app (J⟦b⟧) ≫
          HomologicalComplex.restrictionMap
            ((α.mapHomologicalComplex (.up ℤ)).app (J⟦b⟧))
            ComplexShape.embeddingUpNat := by
    apply HomologicalComplex.hom_ext
    intro n
    change α.app ((J⟦b⟧).X (n : ℤ)) ≫ 𝟙 _ =
      𝟙 _ ≫ α.app ((J⟦b⟧).X (n : ℤ))
    rw [Category.comp_id, Category.id_comp]
  let Hn := HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)
  have h₁ : Hn.map ((α.mapHomologicalComplex (.up ℕ)).app
      ((J⟦b⟧).restriction ComplexShape.embeddingUpNat)) ≫
      Hn.map ((HomologicalComplex.restrictionFunctorCompMapIso
        ComplexShape.embeddingUpNat G).hom.app (J⟦b⟧)) =
    Hn.map ((HomologicalComplex.restrictionFunctorCompMapIso
      ComplexShape.embeddingUpNat F).hom.app (J⟦b⟧)) ≫
      Hn.map (HomologicalComplex.restrictionMap
        ((α.mapHomologicalComplex (.up ℤ)).app (J⟦b⟧)) ComplexShape.embeddingUpNat) :=
    (Hn.map_comp _ _).symm.trans ((congrArg Hn.map hRestr).trans (Hn.map_comp _ _))
  have h₂ := HomologicalComplex.restrictionHomologyIso_naturality
    ((α.mapHomologicalComplex (.up ℤ)).app (J⟦b⟧))
    ComplexShape.embeddingUpNat k (k + 1) (k + 2) (by simp) (by simp)
    (i' := (k : ℤ)) (j' := ((k + 1 : ℕ) : ℤ)) (k' := ((k + 2 : ℕ) : ℤ))
    rfl rfl rfl (by simp) (by simp [add_assoc])
  have hShift : (α.mapHomologicalComplex (.up ℤ)).app (J⟦b⟧) ≫
      (G.mapCochainComplexShiftIso b).hom.app J =
    (F.mapCochainComplexShiftIso b).hom.app J ≫
      ((α.mapHomologicalComplex (.up ℤ)).app J)⟦b⟧' := by
    apply HomologicalComplex.hom_ext
    intro n
    change α.app (J.X (n + b)) ≫ 𝟙 _ = 𝟙 _ ≫ α.app (J.X (n + b))
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have h₃ := congrArg
    (HomologicalComplex.homologyFunctor D (.up ℤ) ((k + 1 : ℕ) : ℤ)).map hShift
  have h₄ := (CochainComplex.ShiftSequence.shiftIso D b ((k + 1 : ℕ) : ℤ)
    (b + ((k + 1 : ℕ) : ℤ)) rfl).hom.naturality
      ((α.mapHomologicalComplex (.up ℤ)).app J)
  simp only [Functor.comp_map] at h₄
  simp only [Functor.map_comp, Functor.comp_map] at h₃
  let Hz := HomologicalComplex.homologyFunctor D (.up ℤ) ((k + 1 : ℕ) : ℤ)
  let Ht := HomologicalComplex.homologyFunctor D (.up ℤ) (b + ((k + 1 : ℕ) : ℤ))
  let a₁ := Hn.map ((HomologicalComplex.restrictionFunctorCompMapIso
    ComplexShape.embeddingUpNat F).hom.app (J⟦b⟧))
  let b₁ := Hn.map ((HomologicalComplex.restrictionFunctorCompMapIso
    ComplexShape.embeddingUpNat G).hom.app (J⟦b⟧))
  let a₂ := (((F.mapHomologicalComplex (.up ℤ)).obj (J⟦b⟧)).restrictionHomologyIso
    ComplexShape.embeddingUpNat k (k + 1) (k + 2) (by simp) (by simp)
    (i' := (k : ℤ)) (j' := ((k + 1 : ℕ) : ℤ)) (k' := ((k + 2 : ℕ) : ℤ))
    rfl rfl rfl (by simp) (by simp [add_assoc])).hom
  let b₂ := (((G.mapHomologicalComplex (.up ℤ)).obj (J⟦b⟧)).restrictionHomologyIso
    ComplexShape.embeddingUpNat k (k + 1) (k + 2) (by simp) (by simp)
    (i' := (k : ℤ)) (j' := ((k + 1 : ℕ) : ℤ)) (k' := ((k + 2 : ℕ) : ℤ))
    rfl rfl rfl (by simp) (by simp [add_assoc])).hom
  let a₃ := Hz.map ((F.mapCochainComplexShiftIso b).hom.app J)
  let b₃ := Hz.map ((G.mapCochainComplexShiftIso b).hom.app J)
  let a₄ := (CochainComplex.ShiftSequence.shiftIso D b ((k + 1 : ℕ) : ℤ)
    (b + ((k + 1 : ℕ) : ℤ)) rfl).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj J)
  let b₄ := (CochainComplex.ShiftSequence.shiftIso D b ((k + 1 : ℕ) : ℤ)
    (b + ((k + 1 : ℕ) : ℤ)) rfl).hom.app ((G.mapHomologicalComplex (.up ℤ)).obj J)
  let v₀ := Hn.map ((α.mapHomologicalComplex (.up ℕ)).app
    ((J⟦b⟧).restriction ComplexShape.embeddingUpNat))
  let v₁ := Hn.map (HomologicalComplex.restrictionMap
    ((α.mapHomologicalComplex (.up ℤ)).app (J⟦b⟧)) ComplexShape.embeddingUpNat)
  let v₂ := Hz.map ((α.mapHomologicalComplex (.up ℤ)).app (J⟦b⟧))
  let v₃ := Hz.map (((α.mapHomologicalComplex (.up ℤ)).app J)⟦b⟧')
  let v₄ := Ht.map ((α.mapHomologicalComplex (.up ℤ)).app J)
  have sq₁ : CommSq v₀ a₁ b₁ v₁ := ⟨h₁⟩
  have sq₂ : CommSq v₁ a₂ b₂ v₂ := ⟨h₂⟩
  have sq₃ : CommSq v₂ a₃ b₃ v₃ := ⟨h₃⟩
  have sq₄ : CommSq v₃ a₄ b₄ v₄ := ⟨h₄⟩
  change v₀ ≫ (b₁ ≫ b₂ ≫ b₃ ≫ b₄) = (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ v₄
  exact (sq₁.vert_comp (sq₂.vert_comp (sq₃.vert_comp sq₄))).w

variable [HasInjectiveResolutions C]

/-- The actual action of a coefficient natural transformation on mapped
cochain homology commutes with the native right-derived action on the
original degree-`b` cycle object. Both comparisons use the same supplied
signed tail resolution and its actual cycle augmentation. -/
@[reassoc]
lemma mapHomologyIsoRightDerivedCyclesOfExactTail_coefficient_naturality
    (α : F ⟶ G) (J : CochainComplex C ℤ) [∀ q : ℤ, Injective (J.X q)] (b : ℤ)
    (hExact : ∀ q : ℤ, b < q → J.ExactAt q) (p : ℕ) (hp : 0 < p) :
    (HomologicalComplex.homologyFunctor D (.up ℤ) (b + (p : ℤ))).map
        ((α.mapHomologicalComplex (.up ℤ)).app J) ≫
      (mapHomologyIsoRightDerivedCyclesOfExactTail G J b hExact p hp).hom =
        (mapHomologyIsoRightDerivedCyclesOfExactTail F J b hExact p hp).hom ≫
          (NatTrans.rightDerived α p).app (J.cycles b) := by
  cases p with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hp)
  | succ k =>
      let I := CochainComplex.injectiveResolutionOfExactAbove J b hExact
      have hI : (I.isoRightDerivedObj F (k + 1)).inv ≫
          (NatTrans.rightDerived α (k + 1)).app (J.cycles b) =
        (HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map
          ((α.mapHomologicalComplex (.up ℕ)).app I.cocomplex) ≫
            (I.isoRightDerivedObj G (k + 1)).inv := by
        rw [InjectiveResolution.rightDerived_app_eq α I (k + 1)]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      have ht := tailCoefficientComparisonIso_naturality α J b k
      have htI : (HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map
          ((α.mapHomologicalComplex (.up ℕ)).app I.cocomplex) ≫
          (tailCoefficientComparisonIso G J b k).hom =
        (tailCoefficientComparisonIso F J b k).hom ≫
          (HomologicalComplex.homologyFunctor D (.up ℤ)
            (b + ((k + 1 : ℕ) : ℤ))).map
              ((α.mapHomologicalComplex (.up ℤ)).app J) := by
        change (HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map
          ((α.mapHomologicalComplex (.up ℕ)).app
            ((J⟦b⟧).restriction ComplexShape.embeddingUpNat)) ≫
            (tailCoefficientComparisonIso G J b k).hom = _
        exact ht
      have htinv : (HomologicalComplex.homologyFunctor D (.up ℤ)
          (b + ((k + 1 : ℕ) : ℤ))).map
            ((α.mapHomologicalComplex (.up ℤ)).app J) ≫
              (tailCoefficientComparisonIso G J b k).inv =
        (tailCoefficientComparisonIso F J b k).inv ≫
          (HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map
            ((α.mapHomologicalComplex (.up ℕ)).app I.cocomplex) := by
        apply (cancel_mono (tailCoefficientComparisonIso G J b k).hom).1
        calc
          ((HomologicalComplex.homologyFunctor D (.up ℤ)
              (b + ((k + 1 : ℕ) : ℤ))).map
                ((α.mapHomologicalComplex (.up ℤ)).app J) ≫
                (tailCoefficientComparisonIso G J b k).inv) ≫
                (tailCoefficientComparisonIso G J b k).hom =
              (HomologicalComplex.homologyFunctor D (.up ℤ)
                (b + ((k + 1 : ℕ) : ℤ))).map
                  ((α.mapHomologicalComplex (.up ℤ)).app J) := by
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          _ = (tailCoefficientComparisonIso F J b k).inv ≫
              ((tailCoefficientComparisonIso F J b k).hom ≫
                (HomologicalComplex.homologyFunctor D (.up ℤ)
                  (b + ((k + 1 : ℕ) : ℤ))).map
                    ((α.mapHomologicalComplex (.up ℤ)).app J)) := by
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          _ = (tailCoefficientComparisonIso F J b k).inv ≫
              ((HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map
                ((α.mapHomologicalComplex (.up ℕ)).app I.cocomplex) ≫
                  (tailCoefficientComparisonIso G J b k).hom) :=
            congrArg (fun a ↦ (tailCoefficientComparisonIso F J b k).inv ≫ a) htI.symm
          _ = ((tailCoefficientComparisonIso F J b k).inv ≫
              (HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map
                ((α.mapHomologicalComplex (.up ℕ)).app I.cocomplex)) ≫
              (tailCoefficientComparisonIso G J b k).hom := (Category.assoc _ _ _).symm
      have hprojF : ((mapTranslatedTailHomologyIso F J b k).symm ≪≫
          (I.isoRightDerivedObj F (k + 1)).symm).hom =
          (tailCoefficientComparisonIso F J b k).inv ≫
            (I.isoRightDerivedObj F (k + 1)).inv := by
        exact (Iso.trans_hom (mapTranslatedTailHomologyIso F J b k).symm
          (I.isoRightDerivedObj F (k + 1)).symm).trans
            (congrArg₂ (fun a b ↦ a ≫ b)
              (Iso.symm_hom (mapTranslatedTailHomologyIso F J b k))
              (Iso.symm_hom (I.isoRightDerivedObj F (k + 1))))
      have hprojG : ((mapTranslatedTailHomologyIso G J b k).symm ≪≫
          (I.isoRightDerivedObj G (k + 1)).symm).hom =
          (tailCoefficientComparisonIso G J b k).inv ≫
            (I.isoRightDerivedObj G (k + 1)).inv := by
        exact (Iso.trans_hom (mapTranslatedTailHomologyIso G J b k).symm
          (I.isoRightDerivedObj G (k + 1)).symm).trans
            (congrArg₂ (fun a b ↦ a ≫ b)
              (Iso.symm_hom (mapTranslatedTailHomologyIso G J b k))
              (Iso.symm_hom (I.isoRightDerivedObj G (k + 1))))
      simp only [mapHomologyIsoRightDerivedCyclesOfExactTail, Nat.casesAuxOn]
      erw [hprojG, hprojF]
      let M := (HomologicalComplex.homologyFunctor D (.up ℤ)
        (b + ((k + 1 : ℕ) : ℤ))).map ((α.mapHomologicalComplex (.up ℤ)).app J)
      let N := (HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).map
        ((α.mapHomologicalComplex (.up ℕ)).app I.cocomplex)
      exact (Category.assoc M (tailCoefficientComparisonIso G J b k).inv
        (I.isoRightDerivedObj G (k + 1)).inv).symm.trans
          ((congrArg (fun a ↦ a ≫ (I.isoRightDerivedObj G (k + 1)).inv) htinv).trans
            ((Category.assoc (tailCoefficientComparisonIso F J b k).inv N
              (I.isoRightDerivedObj G (k + 1)).inv).trans
                (congrArg (fun a ↦ (tailCoefficientComparisonIso F J b k).inv ≫ a) hI.symm)))

end CategoryTheory.Functor
