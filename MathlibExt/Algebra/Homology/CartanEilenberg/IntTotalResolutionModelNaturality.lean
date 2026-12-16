/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalResolutionModel
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntAugmentationMaps

/-!
# Naturality of the bounded Cartan–Eilenberg total model

An original chain map and a bicomplex map satisfying the augmentation square
give a map between the bounded projective total models. Their bounds may be
different. The localized augmentation and the left-derived computation commute
with these actual maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC wC uD vD wD

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {A B : ChainComplex C ℤ}

/-- Degree negation of an original chain map between independently bounded complexes. -/
def originalCochainMinusMap (f : A ⟶ B) (bA bB : ℤ)
    (hA : ∀ p : ℤ, p < bA → IsZero (A.X p))
    (hB : ∀ p : ℤ, p < bB → IsZero (B.X p)) :
    originalCochainMinus A bA hA ⟶ originalCochainMinus B bB hB :=
  ObjectProperty.homMk ((ChainComplex.cochainComplexEquivalence C).functor.map f)

variable (P : CartanEilenbergResolutionInt A) (Q : CartanEilenbergResolutionInt B)
  [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
  [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]

/-- The original bicomplex map gives a map between the bounded cochain total models. -/
def totalCochainMinusMap (w : P.bicomplex ⟶ Q.bicomplex) (bA bB : ℤ)
    (hA : ∀ p : ℤ, p < bA → IsZero (A.X p))
    (hB : ∀ p : ℤ, p < bB → IsZero (B.X p)) :
    P.totalCochainMinus bA hA ⟶ Q.totalCochainMinus bB hB :=
  ObjectProperty.homMk ((ChainComplex.cochainComplexEquivalence C).functor.map
    (HomologicalComplex₂.total.map w (ComplexShape.down ℤ)))

variable [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
  [(resolutionZeroTarget B).HasTotal (ComplexShape.down ℤ)]

omit [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
  [(resolutionZeroTarget B).HasTotal (ComplexShape.down ℤ)] in
/-- The original augmentation square survives degree negation and bounded restriction. -/
@[reassoc]
theorem totalCochainAugmentation_naturality (f : A ⟶ B)
    (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug ≫ f) (bA bB : ℤ)
    (hA : ∀ p : ℤ, p < bA → IsZero (A.X p))
    (hB : ∀ p : ℤ, p < bB → IsZero (B.X p)) :
    P.totalCochainMinusMap Q w bA bB hA hB ≫ Q.totalCochainAugmentation bB hB =
      P.totalCochainAugmentation bA hA ≫ originalCochainMinusMap f bA bB hA hB := by
  apply ObjectProperty.hom_ext
  let N := (ChainComplex.cochainComplexEquivalence C).functor
  change N.map (HomologicalComplex₂.total.map w (ComplexShape.down ℤ)) ≫
      N.map Q.totalAugmentation = N.map P.totalAugmentation ≫ N.map f
  exact (N.map_comp _ _).symm.trans
    ((N.congr_map (P.totalAugmentation_naturality Q f w hw)).trans (N.map_comp _ _))

variable [HasDerivedCategory.{wC} C]

/-- The localized total augmentation commutes with the original compatible maps. -/
@[reassoc]
theorem localizedTotalAugmentationIso_naturality (f : A ⟶ B)
    (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug ≫ f) (bA bB : ℤ)
    (hA : ∀ p : ℤ, p < bA → IsZero (A.X p))
    (hB : ∀ p : ℤ, p < bB → IsZero (B.X p)) :
    (DerivedCategory.Minus.Q C).map (P.totalCochainMinusMap Q w bA bB hA hB) ≫
        (Q.localizedTotalAugmentationIso bB hB).hom =
      (P.localizedTotalAugmentationIso bA hA).hom ≫
        (DerivedCategory.Minus.Q C).map (originalCochainMinusMap f bA bB hA hB) := by
  let L := DerivedCategory.Minus.Q C
  change L.map (P.totalCochainMinusMap Q w bA bB hA hB) ≫
      L.map (Q.totalCochainAugmentation bB hB) =
    L.map (P.totalCochainAugmentation bA hA) ≫
      L.map (originalCochainMinusMap f bA bB hA hB)
  exact (L.map_comp _ _).symm.trans
    ((L.congr_map (P.totalCochainAugmentation_naturality Q f w hw bA bB hA hB)).trans
      (L.map_comp _ _))

/-- The inverse localized augmentation transports the original map to the actual total map. -/
@[reassoc]
theorem localizedTotalAugmentationIso_inv_naturality (f : A ⟶ B)
    (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug ≫ f) (bA bB : ℤ)
    (hA : ∀ p : ℤ, p < bA → IsZero (A.X p))
    (hB : ∀ p : ℤ, p < bB → IsZero (B.X p)) :
    (DerivedCategory.Minus.Q C).map (originalCochainMinusMap f bA bB hA hB) ≫
        (Q.localizedTotalAugmentationIso bB hB).inv =
      (P.localizedTotalAugmentationIso bA hA).inv ≫
        (DerivedCategory.Minus.Q C).map (P.totalCochainMinusMap Q w bA bB hA hB) := by
  let a := P.localizedTotalAugmentationIso bA hA
  let b := Q.localizedTotalAugmentationIso bB hB
  let u := (DerivedCategory.Minus.Q C).map (P.totalCochainMinusMap Q w bA bB hA hB)
  let v := (DerivedCategory.Minus.Q C).map (originalCochainMinusMap f bA bB hA hB)
  have h : u ≫ b.hom = a.hom ≫ v :=
    P.localizedTotalAugmentationIso_naturality Q f w hw bA bB hA hB
  change v ≫ b.inv = a.inv ≫ u
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    (congrArg (fun k => a.inv ≫ k ≫ b.inv) h).symm

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughProjectives C] (F : C ⥤ D) [F.Additive]

/-- Left-derived computation on the bounded CE totals respects the compatible original maps. -/
@[reassoc]
theorem leftDerivedTotalModelIso_naturality (f : A ⟶ B)
    (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug ≫ f) (bA bB : ℤ)
    (hA : ∀ p : ℤ, p < bA → IsZero (A.X p))
    (hB : ∀ p : ℤ, p < bB → IsZero (B.X p)) :
    F.leftDerivedFunctorMinus.map
        ((DerivedCategory.Minus.Q C).map (originalCochainMinusMap f bA bB hA hB)) ≫
        (Q.leftDerivedTotalModelIso F bB hB).hom =
      (P.leftDerivedTotalModelIso F bA hA).hom ≫
        (DerivedCategory.Minus.Q D).map
          (F.mapCochainComplexMinus.map (P.totalCochainMinusMap Q w bA bB hA hB)) := by
  letI : ∀ n : ℤ, Projective ((P.totalCochainMinus bA hA).obj.X n) :=
    P.projective_totalCochainMinus_X bA hA
  letI : ∀ n : ℤ, Projective ((Q.totalCochainMinus bB hB).obj.X n) :=
    Q.projective_totalCochainMinus_X bB hB
  let a := P.localizedTotalAugmentationIso bA hA
  let b := Q.localizedTotalAugmentationIso bB hB
  let t := P.totalCochainMinusMap Q w bA bB hA hB
  let v := (DerivedCategory.Minus.Q C).map (originalCochainMinusMap f bA bB hA hB)
  let u := (DerivedCategory.Minus.Q C).map t
  let L := F.leftDerivedFunctorMinus
  let cP := (F.leftDerivedFunctorMinusObjIso (P.totalCochainMinus bA hA)).hom
  let cQ := (F.leftDerivedFunctorMinusObjIso (Q.totalCochainMinus bB hB)).hom
  let z := (DerivedCategory.Minus.Q D).map (F.mapCochainComplexMinus.map t)
  have h₁ : v ≫ b.inv = a.inv ≫ u :=
    P.localizedTotalAugmentationIso_inv_naturality Q f w hw bA bB hA hB
  have h₂ : L.map u ≫ cQ = cP ≫ z := by
    have h := F.leftDerivedFunctorMinusCounit.naturality t
    change L.map u ≫ cQ = cP ≫ z at h
    exact h
  change L.map v ≫ (L.map b.inv ≫ cQ) = (L.map a.inv ≫ cP) ≫ z
  calc
    _ = L.map (v ≫ b.inv) ≫ cQ := by rw [Functor.map_comp, Category.assoc]
    _ = L.map (a.inv ≫ u) ≫ cQ := congrArg (fun k => L.map k ≫ cQ) h₁
    _ = L.map a.inv ≫ (L.map u ≫ cQ) := by rw [Functor.map_comp, Category.assoc]
    _ = L.map a.inv ≫ (cP ≫ z) := congrArg (fun k => L.map a.inv ≫ k) h₂
    _ = _ := (Category.assoc _ _ _).symm

end CategoryTheory.CartanEilenbergResolutionInt
