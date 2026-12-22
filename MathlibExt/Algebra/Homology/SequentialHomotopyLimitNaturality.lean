/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitCoefficients

/-!
# Naturality of coefficient transport on the actual shifted-cone holim

The native cone projections determine every map to a cone. Their actual
formulas reduce coefficient naturality to the existing product-comparison
square. This applies to infinite towers without a product-preservation
premise. Preservation is needed only for the previously earned isomorphism.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]

private theorem upInt_has_predecessor : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j :=
  fun j => ⟨j - 1, by change j - 1 + 1 = j; omega⟩

namespace mappingCone

variable {K L K' L' : CochainComplex C ℤ} (f : K ⟶ L) (g : K' ⟶ L')
  (α : Arrow.mk f ⟶ Arrow.mk g)

/-- The actual arrow-induced cone map commutes with the first native projection. -/
@[reassoc]
theorem mapArrowHom_first (i j : ℤ) (hij : i + 1 = j) :
    (homotopyCofiber.mapArrowHom f g upInt_has_predecessor α).f i ≫
        (fst g).1.v i j hij = (fst f).1.v i j hij ≫ α.left.f j := by
  change (homotopyCofiber.mapArrowHom f g upInt_has_predecessor α).f i ≫
      homotopyCofiber.fstX g i j hij = homotopyCofiber.fstX f i j hij ≫ α.left.f j
  simp [homotopyCofiber.mapArrowHom, homotopyCofiber.desc_f _ _ _ i j hij,
    homotopyCofiber.inrCompHomotopy_hom g upInt_has_predecessor j i hij,
    Category.assoc]

/-- The actual arrow-induced cone map commutes with the second native projection. -/
@[reassoc]
theorem mapArrowHom_second (i : ℤ) :
    (homotopyCofiber.mapArrowHom f g upInt_has_predecessor α).f i ≫
        (snd g).v i i (add_zero i) = (snd f).v i i (add_zero i) ≫ α.right.f i := by
  change (homotopyCofiber.mapArrowHom f g upInt_has_predecessor α).f i ≫
      homotopyCofiber.sndX g i = homotopyCofiber.sndX f i ≫ α.right.f i
  simp [homotopyCofiber.mapArrowHom, homotopyCofiber.desc_f _ _ _ i (i + 1) rfl,
    homotopyCofiber.inrCompHomotopy_hom g upInt_has_predecessor (i + 1) i rfl,
    Category.assoc]

variable (Φ : C ⥤ D) [Φ.Additive]

/-- The native additive cone comparison sends its first projection to the mapped projection. -/
@[reassoc]
theorem mapHomologicalComplexIso_first (i j : ℤ) (hij : i + 1 = j) :
    (mapHomologicalComplexIso f Φ).hom.f i ≫
        (fst ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f)).1.v i j hij =
      Φ.map ((fst f).1.v i j hij) := by
  change (mapHomologicalComplexXIso f Φ i).hom ≫ _ = _
  rw [mapHomologicalComplexXIso_eq f Φ i j hij]
  simp only [mapHomologicalComplexXIso'_hom, Preadditive.add_comp, Category.assoc,
    inl_v_fst_v, inr_f_fst_v, Category.comp_id, comp_zero, add_zero]

/-- The second projection also uses the actual native additive cone comparison. -/
@[reassoc]
theorem mapHomologicalComplexIso_second (i : ℤ) :
    (mapHomologicalComplexIso f Φ).hom.f i ≫
        (snd ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f)).v i i (add_zero i) =
      Φ.map ((snd f).v i i (add_zero i)) := by
  change (mapHomologicalComplexXIso f Φ i).hom ≫ _ = _
  rw [mapHomologicalComplexXIso_eq f Φ i (i + 1) rfl]
  simp only [mapHomologicalComplexXIso'_hom, Preadditive.add_comp, Category.assoc,
    inl_v_snd_v, inr_f_snd_v, Category.comp_id, comp_zero, zero_add]

end mappingCone

variable [HasCountableProducts (CochainComplex C ℤ)]
  [HasCountableProducts (CochainComplex D ℤ)] (Φ : C ⥤ D) [Φ.Additive]

/-- Strict tower maps commute with the first actual cone projection. -/
@[reassoc]
theorem sequentialHomotopyLimitConeMap_first
    {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : A ⟶ B)
    (i j : ℤ) (hij : i + 1 = j) :
    (sequentialHomotopyLimitConeMap α).f i ≫
        (mappingCone.fst (sequentialDifference B)).1.v i j hij =
      (mappingCone.fst (sequentialDifference A)).1.v i j hij ≫ (sequentialProductMap α).f j := by
  simpa only [sequentialHomotopyLimitConeMap, sequentialDifferenceArrowMap, Arrow.homMk_left]
    using mappingCone.mapArrowHom_first (sequentialDifference A) (sequentialDifference B)
      (sequentialDifferenceArrowMap α) i j hij

/-- Strict tower maps commute with the second actual cone projection. -/
@[reassoc]
theorem sequentialHomotopyLimitConeMap_second
    {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : A ⟶ B) (i : ℤ) :
    (sequentialHomotopyLimitConeMap α).f i ≫
        (mappingCone.snd (sequentialDifference B)).v i i (add_zero i) =
      (mappingCone.snd (sequentialDifference A)).v i i (add_zero i) ≫ (sequentialProductMap α).f i := by
  simpa only [sequentialHomotopyLimitConeMap, sequentialDifferenceArrowMap, Arrow.homMk_right]
    using mappingCone.mapArrowHom_second (sequentialDifference A) (sequentialDifference B)
      (sequentialDifferenceArrowMap α) i

/-- The coefficient cone map has the actual product comparison in its first projection. -/
@[reassoc]
theorem sequentialHomotopyLimitConeCoefficientMap_first
    (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (hij : i + 1 = j) :
    (sequentialHomotopyLimitConeCoefficientMap Φ A).f i ≫
        (mappingCone.fst
          (sequentialDifference (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)))).1.v i j hij =
      Φ.map ((mappingCone.fst (sequentialDifference A)).1.v i j hij) ≫
        (piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun n => A.obj (Opposite.op n))).f j := by
  simp only [sequentialHomotopyLimitConeCoefficientMap, HomologicalComplex.comp_f,
    Category.assoc, mappingCone.mapArrowHom_first,
    sequentialCoefficientDifferenceArrow, Arrow.homMk_left]
  rw [← Category.assoc, mappingCone.mapHomologicalComplexIso_first]

/-- The second projection uses the same actual product comparison in its own degree. -/
@[reassoc]
theorem sequentialHomotopyLimitConeCoefficientMap_second
    (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (sequentialHomotopyLimitConeCoefficientMap Φ A).f i ≫
        (mappingCone.snd
          (sequentialDifference (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)))).v i i (add_zero i) =
      Φ.map ((mappingCone.snd (sequentialDifference A)).v i i (add_zero i)) ≫
        (piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun n => A.obj (Opposite.op n))).f i := by
  simp only [sequentialHomotopyLimitConeCoefficientMap, HomologicalComplex.comp_f,
    Category.assoc, mappingCone.mapArrowHom_second,
    sequentialCoefficientDifferenceArrow, Arrow.homMk_right]
  rw [← Category.assoc, mappingCone.mapHomologicalComplexIso_second]

/-- Coefficient transport is natural on actual strict tower maps, with no preservation premise. -/
@[reassoc]
theorem sequentialHomotopyLimitConeCoefficientMap_naturality
    {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : A ⟶ B) :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialHomotopyLimitConeMap α) ≫
        sequentialHomotopyLimitConeCoefficientMap Φ B =
      sequentialHomotopyLimitConeCoefficientMap Φ A ≫
        sequentialHomotopyLimitConeMap
          (Functor.whiskerRight α (Φ.mapHomologicalComplex (ComplexShape.up ℤ))) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply (mappingCone.ext_to_iff
    (sequentialDifference (B ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ))) i (i + 1) rfl _ _).2
  constructor
  · have h := congrArg (fun t => t.f (i + 1))
      (sequentialProductMap_piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) α)
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at h
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      Category.assoc, sequentialHomotopyLimitConeCoefficientMap_first,
      sequentialHomotopyLimitConeCoefficientMap_first_assoc, sequentialHomotopyLimitConeMap_first]
    rw [← Category.assoc, ← Φ.map_comp, sequentialHomotopyLimitConeMap_first,
      Φ.map_comp, Category.assoc, h]
  · have h := congrArg (fun t => t.f i)
      (sequentialProductMap_piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) α)
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at h
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      Category.assoc, sequentialHomotopyLimitConeCoefficientMap_second,
      sequentialHomotopyLimitConeCoefficientMap_second_assoc, sequentialHomotopyLimitConeMap_second]
    rw [← Category.assoc, ← Φ.map_comp, sequentialHomotopyLimitConeMap_second,
      Φ.map_comp, Category.assoc, h]

/-- The naturality square remains a square of the actual shifted-cone holim chain maps. -/
@[reassoc]
theorem sequentialHomotopyLimitCoefficientMap_naturality
    {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : A ⟶ B) :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialHomotopyLimitMap α) ≫
        sequentialHomotopyLimitCoefficientMap Φ B =
      sequentialHomotopyLimitCoefficientMap Φ A ≫
        sequentialHomotopyLimitMap
          (Functor.whiskerRight α (Φ.mapHomologicalComplex (ComplexShape.up ℤ))) := by
  dsimp only [sequentialHomotopyLimitMap, sequentialHomotopyLimitCoefficientMap]
  rw [← Category.assoc,
    ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (-1)).hom.naturality,
    Category.assoc, ← Functor.map_comp, sequentialHomotopyLimitConeCoefficientMap_naturality,
    Functor.map_comp, Category.assoc]

/-- The actual generic coefficient comparison is a natural transformation of holim functors. -/
def sequentialHomotopyLimitCoefficientNatTrans :
    sequentialHomotopyLimitFunctor (C := C) ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      (Functor.whiskeringRight ℕᵒᵖ (CochainComplex C ℤ) (CochainComplex D ℤ)).obj
        (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ sequentialHomotopyLimitFunctor (C := D) where
  app := sequentialHomotopyLimitCoefficientMap Φ
  naturality := sequentialHomotopyLimitCoefficientMap_naturality Φ

end CochainComplex
