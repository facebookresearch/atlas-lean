/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalResolutionModelNaturality

/-!
# Independence of the bounded CE total model

Two projective Cartan–Eilenberg totals of the same bounded complex compute
the same left-derived value. Their computation isomorphisms give a canonical
comparison, independently of a chosen bicomplex map. A compatible bicomplex
map represents this comparison, and the comparisons compose coherently.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC wC uD vD wD

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  [EnoughProjectives C] {A : ChainComplex C ℤ}
  [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- Two actual bounded CE totals compute the same derived value of the original complex. -/
def mappedTotalModelComparisonIso (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)] (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    (DerivedCategory.Minus.Q D).obj
        (F.mapCochainComplexMinus.obj (P.totalCochainMinus b hA)) ≅
      (DerivedCategory.Minus.Q D).obj
        (F.mapCochainComplexMinus.obj (Q.totalCochainMinus b hA)) :=
  (P.leftDerivedTotalModelIso F b hA).symm ≪≫ Q.leftDerivedTotalModelIso F b hA

/-- The canonical comparison from a model to itself is the identity. -/
@[simp]
theorem mappedTotalModelComparisonIso_refl (P : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)] (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    mappedTotalModelComparisonIso F P P b hA = Iso.refl _ := by
  apply Iso.ext
  change (P.leftDerivedTotalModelIso F b hA).inv ≫
      (P.leftDerivedTotalModelIso F b hA).hom = 𝟙 _
  exact (P.leftDerivedTotalModelIso F b hA).inv_hom_id

/-- Comparisons between three CE choices satisfy the composition law. -/
@[reassoc]
theorem mappedTotalModelComparisonIso_hom_comp (P Q R : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [R.bicomplex.HasTotal (ComplexShape.down ℤ)] (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    (mappedTotalModelComparisonIso F P Q b hA).hom ≫
        (mappedTotalModelComparisonIso F Q R b hA).hom =
      (mappedTotalModelComparisonIso F P R b hA).hom := by
  change ((P.leftDerivedTotalModelIso F b hA).inv ≫
      (Q.leftDerivedTotalModelIso F b hA).hom) ≫
      ((Q.leftDerivedTotalModelIso F b hA).inv ≫
        (R.leftDerivedTotalModelIso F b hA).hom) =
    (P.leftDerivedTotalModelIso F b hA).inv ≫ (R.leftDerivedTotalModelIso F b hA).hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Any actual bicomplex map over the identity represents the canonical derived comparison. -/
theorem mappedTotalModelComparisonIso_hom_eq_map (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    (w : P.bicomplex ⟶ Q.bicomplex) (hw : colZeroMap w ≫ Q.aug = P.aug)
    (b : ℤ) (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    (mappedTotalModelComparisonIso F P Q b hA).hom =
      (DerivedCategory.Minus.Q D).map
        (F.mapCochainComplexMinus.map (P.totalCochainMinusMap Q w b b hA hA)) := by
  have hId : originalCochainMinusMap (𝟙 A) b b hA hA =
      𝟙 (originalCochainMinus A b hA) := by
    apply ObjectProperty.hom_ext
    change (ChainComplex.cochainComplexEquivalence C).functor.map (𝟙 A) =
      𝟙 ((ChainComplex.cochainComplexEquivalence C).functor.obj A)
    exact (ChainComplex.cochainComplexEquivalence C).functor.map_id A
  have h : (Q.leftDerivedTotalModelIso F b hA).hom =
      (P.leftDerivedTotalModelIso F b hA).hom ≫
        (DerivedCategory.Minus.Q D).map
          (F.mapCochainComplexMinus.map (P.totalCochainMinusMap Q w b b hA hA)) := by
    simpa only [hId, Functor.map_id, Category.id_comp] using
      P.leftDerivedTotalModelIso_naturality Q F (𝟙 A) w
        (hw.trans (Category.comp_id P.aug).symm) b b hA hA
  change (P.leftDerivedTotalModelIso F b hA).inv ≫
      (Q.leftDerivedTotalModelIso F b hA).hom = _
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun k => (P.leftDerivedTotalModelIso F b hA).inv ≫ k) h

/-- Two compatible bicomplex maps induce the same map on the computed derived values. -/
theorem mappedTotalModelMap_eq (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    (w₁ w₂ : P.bicomplex ⟶ Q.bicomplex)
    (h₁ : colZeroMap w₁ ≫ Q.aug = P.aug) (h₂ : colZeroMap w₂ ≫ Q.aug = P.aug)
    (b : ℤ) (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    (DerivedCategory.Minus.Q D).map
        (F.mapCochainComplexMinus.map (P.totalCochainMinusMap Q w₁ b b hA hA)) =
      (DerivedCategory.Minus.Q D).map
        (F.mapCochainComplexMinus.map (P.totalCochainMinusMap Q w₂ b b hA hA)) :=
  (mappedTotalModelComparisonIso_hom_eq_map F P Q w₁ h₁ b hA).symm.trans
    (mappedTotalModelComparisonIso_hom_eq_map F P Q w₂ h₂ b hA)

end CategoryTheory.CartanEilenbergResolutionInt
