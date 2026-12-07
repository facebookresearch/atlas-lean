/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialLimit
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFunctorComparison
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Coefficient comparison of actual first derived sequential limits

The original product-difference cokernel computes the actual first right-derived
limit. An additive functor preserving finite colimits therefore induces a
comparison from the coefficient image of that derived limit to the derived limit
of the mapped tower. Its defining quotient equation uses the native product
comparison, so no preservation of products is needed to construct the map.

Tower morphisms, coefficient transformations and composition of coefficient
functors commute with this comparison. Preservation of the particular tower
product earns its isomorphism property. All comparisons use the proved derived
limit/cokernel identification; no output isomorphism or new difference operator
is supplied as a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Limits.SequentialCoefficient

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ D)]

/-- The original first right-derived inverse-limit functor. -/
abbrev derivedOne : (ℕᵒᵖ ⥤ C) ⥤ C :=
  (lim (J := ℕᵒᵖ) (C := C)).rightDerived 1

/-- Coefficients act on an inverse tower by ordinary functor composition. -/
abbrev towerFunctor (F : C ⥤ D) : (ℕᵒᵖ ⥤ C) ⥤ (ℕᵒᵖ ⥤ D) :=
  (whiskeringRight ℕᵒᵖ C D).obj F

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

/-- The actual coefficient comparison, through the existing difference cokernel. -/
def comparison (A : ℕᵒᵖ ⥤ C) :
    F.obj ((derivedOne (C := C)).obj A) ⟶ (derivedOne (C := D)).obj (A ⋙ F) :=
  F.map (sequentialLimOneIsoRightDerived A).hom ≫
    sequentialLimOneComparison F A ≫ (sequentialLimOneIsoRightDerived (A ⋙ F)).inv

/-- The comparison sends the mapped original quotient to the actual target
quotient after the native product comparison. -/
@[reassoc]
theorem comparison_projection (A : ℕᵒᵖ ⥤ C) :
    F.map (sequentialRightDerivedOneπ A) ≫ comparison F A =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialRightDerivedOneπ (A ⋙ F) := by
  have hi : F.map (sequentialLimOneIsoRightDerived A).inv ≫
      F.map (sequentialLimOneIsoRightDerived A).hom = 𝟙 _ := by
    rw [← F.map_comp, Iso.inv_hom_id, F.map_id]
  calc
    F.map (sequentialRightDerivedOneπ A) ≫ comparison F A =
        F.map (sequentialLimOneπ A) ≫ sequentialLimOneComparison F A ≫
          (sequentialLimOneIsoRightDerived (A ⋙ F)).inv := by
      simp only [sequentialRightDerivedOneπ, comparison, Functor.map_comp]
      calc
        _ = F.map (sequentialLimOneπ A) ≫
            (F.map (sequentialLimOneIsoRightDerived A).inv ≫
              F.map (sequentialLimOneIsoRightDerived A).hom) ≫
            sequentialLimOneComparison F A ≫
              (sequentialLimOneIsoRightDerived (A ⋙ F)).inv := by
          simp only [Category.assoc]
        _ = _ := by rw [hi, Category.id_comp]
    _ = _ := by
      rw [map_sequentialLimOneπ_comp_comparison_assoc]; rfl

/-- Equality after the actual mapped quotient determines the coefficient map. -/
theorem comparison_ext (A : ℕᵒᵖ ⥤ C) {X : D}
    (f g : F.obj ((derivedOne (C := C)).obj A) ⟶ X)
    (h : F.map (sequentialRightDerivedOneπ A) ≫ f =
      F.map (sequentialRightDerivedOneπ A) ≫ g) : f = g :=
  (cancel_epi (F.map (sequentialRightDerivedOneπ A))).1 h

/-- The comparison is natural in an actual morphism of inverse towers. -/
@[reassoc]
theorem comparison_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    F.map ((derivedOne (C := C)).map a) ≫ comparison F B =
      comparison F A ≫ (derivedOne (C := D)).map (Functor.whiskerRight a F) := by
  apply comparison_ext F A
  calc
    _ = F.map (sequentialProductMap a ≫ sequentialRightDerivedOneπ B) ≫
        comparison F B := by
      rw [← Category.assoc, ← F.map_comp, ← sequentialRightDerivedOneπ_naturality]
    _ = F.map (sequentialProductMap a) ≫ F.map (sequentialRightDerivedOneπ B) ≫
        comparison F B := by
      rw [F.map_comp, Category.assoc]
    _ = F.map (sequentialProductMap a) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) ≫
          sequentialRightDerivedOneπ (B ⋙ F) := by
      rw [comparison_projection]
    _ = piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialProductMap (Functor.whiskerRight a F) ≫
          sequentialRightDerivedOneπ (B ⋙ F) := by
      rw [sequentialProductMap_piComparison_assoc]
    _ = piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialRightDerivedOneπ (A ⋙ F) ≫
          (derivedOne (C := D)).map (Functor.whiskerRight a F) := by
      rw [sequentialRightDerivedOneπ_naturality]
    _ = _ := by rw [comparison_projection_assoc]

/-- A natural coefficient transformation acts on the actual tower objects. -/
abbrev coefficientTowerMap {F G : C ⥤ D} (A : ℕᵒᵖ ⥤ C) (α : F ⟶ G) :
    A ⋙ F ⟶ A ⋙ G := Functor.whiskerLeft A α

/-- Naturality of the native product comparison for coefficient transformations. -/
@[reassoc]
theorem product_coefficient_naturality {F G : C ⥤ D}
    (α : F ⟶ G) (A : ℕᵒᵖ ⥤ C) :
    α.app (sequentialProduct A) ≫ piComparison G (fun n : ℕ => A.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialProductMap (coefficientTowerMap A α) := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, piComparison_comp_π, Category.assoc,
    sequentialProductMap_π, ← Category.assoc, piComparison_comp_π]
  exact (α.naturality (Pi.π (fun n : ℕ => A.obj (op n)) n)).symm

/-- A coefficient transformation commutes with the actual derived-limit comparison. -/
@[reassoc]
theorem comparison_coefficient_naturality (G : C ⥤ D) [G.Additive]
    [PreservesFiniteColimits G] (α : F ⟶ G) (A : ℕᵒᵖ ⥤ C) :
    α.app ((derivedOne (C := C)).obj A) ≫ comparison G A =
      comparison F A ≫ (derivedOne (C := D)).map (coefficientTowerMap A α) := by
  apply comparison_ext F A
  calc
    _ = α.app (sequentialProduct A) ≫ G.map (sequentialRightDerivedOneπ A) ≫
        comparison G A := by
      rw [← Category.assoc, α.naturality, Category.assoc]
    _ = α.app (sequentialProduct A) ≫
        piComparison G (fun n : ℕ => A.obj (op n)) ≫
          sequentialRightDerivedOneπ (A ⋙ G) := by
      rw [comparison_projection]
    _ = piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialProductMap (coefficientTowerMap A α) ≫
          sequentialRightDerivedOneπ (A ⋙ G) := by
      rw [product_coefficient_naturality_assoc]
    _ = piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialRightDerivedOneπ (A ⋙ F) ≫
          (derivedOne (C := D)).map (coefficientTowerMap A α) := by
      rw [sequentialRightDerivedOneπ_naturality]
    _ = _ := by rw [comparison_projection_assoc]

/-- The actual comparisons form a natural transformation of derived functors. -/
def comparisonNatTrans : derivedOne (C := C) ⋙ F ⟶
    towerFunctor F ⋙ derivedOne (C := D) where
  app := comparison F
  naturality a := comparison_naturality F a

/-- Its component is the previously constructed actual cokernel comparison. -/
@[simp]
theorem comparisonNatTrans_app (A : ℕᵒᵖ ⥤ C) :
    (comparisonNatTrans F).app A = comparison F A := rfl

/-- Preservation of the particular tower product earns the comparison isomorphism. -/
instance comparison_isIso (A : ℕᵒᵖ ⥤ C)
    [PreservesLimit (Discrete.functor (fun n : ℕ => A.obj (op n))) F] :
    IsIso (comparison F A) := by
  dsimp only [comparison]
  infer_instance

/-- The coefficient isomorphism uses the actual constructed comparison as its hom. -/
def comparisonIso (A : ℕᵒᵖ ⥤ C)
    [PreservesLimit (Discrete.functor (fun n : ℕ => A.obj (op n))) F] :
    F.obj ((derivedOne (C := C)).obj A) ≅ (derivedOne (C := D)).obj (A ⋙ F) :=
  asIso (comparison F A)

@[simp]
theorem comparisonIso_hom (A : ℕᵒᵖ ⥤ C)
    [PreservesLimit (Discrete.functor (fun n : ℕ => A.obj (op n))) F] :
    (comparisonIso F A).hom = comparison F A := rfl

/-- The inverse earned comparison retains the literal original quotient equation. -/
@[reassoc]
theorem comparisonIso_inverse_projection (A : ℕᵒᵖ ⥤ C)
    [PreservesLimit (Discrete.functor (fun n : ℕ => A.obj (op n))) F] :
    piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialRightDerivedOneπ (A ⋙ F) ≫ (comparisonIso F A).inv =
      F.map (sequentialRightDerivedOneπ A) := by
  change piComparison F (fun n : ℕ => A.obj (op n)) ≫
    sequentialRightDerivedOneπ (A ⋙ F) ≫ inv (comparison F A) = _
  rw [← comparison_projection_assoc]
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Inverse comparisons are natural for actual tower morphisms. -/
@[reassoc]
theorem comparisonIso_inv_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B)
    [PreservesLimit (Discrete.functor (fun n : ℕ => A.obj (op n))) F]
    [PreservesLimit (Discrete.functor (fun n : ℕ => B.obj (op n))) F] :
    (derivedOne (C := D)).map (Functor.whiskerRight a F) ≫ (comparisonIso F B).inv =
      (comparisonIso F A).inv ≫ F.map ((derivedOne (C := C)).map a) := by
  apply (cancel_mono (comparisonIso F B).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    comparisonIso_hom, comparison_naturality, Iso.inv_hom_id_assoc]

/-- The product comparison for identity coefficients is the identity map. -/
theorem product_identity (A : ℕᵒᵖ ⥤ C) :
    piComparison (𝟭 C) (fun n : ℕ => A.obj (op n)) = 𝟙 (sequentialProduct A) := by
  apply Pi.hom_ext
  intro n
  simp only [piComparison_comp_π, Category.id_comp]; rfl

/-- Identity coefficients give the identity on the actual first derived limit. -/
@[simp]
theorem comparison_identity (A : ℕᵒᵖ ⥤ C) : comparison (𝟭 C) A = 𝟙 _ := by
  apply comparison_ext (𝟭 C) A
  simp only [comparison_projection, product_identity, Category.id_comp, Category.comp_id]; rfl

section Composition

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  [HasCountableProducts E] [CountableAB4Star E] [HasLimitsOfShape ℕᵒᵖ E]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ E)]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteColimits G]

/-- Native product comparisons respect composition of coefficients. -/
@[reassoc]
theorem product_composition (A : ℕᵒᵖ ⥤ C) :
    piComparison (F ⋙ G) (fun n : ℕ => A.obj (op n)) =
      G.map (piComparison F (fun n : ℕ => A.obj (op n))) ≫
        piComparison G (fun n : ℕ => (A ⋙ F).obj (op n)) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, piComparison_comp_π, ← G.map_comp]; rfl

/-- The actual derived-limit comparisons compose in the same order as the
coefficient functors. This is earned from their quotient equations. -/
@[reassoc]
theorem comparison_composition (A : ℕᵒᵖ ⥤ C) :
    comparison (F ⋙ G) A = G.map (comparison F A) ≫ comparison G (A ⋙ F) := by
  apply comparison_ext (F ⋙ G) A
  rw [comparison_projection]
  calc
    _ = G.map (piComparison F (fun n : ℕ => A.obj (op n))) ≫
        piComparison G (fun n : ℕ => (A ⋙ F).obj (op n)) ≫
          sequentialRightDerivedOneπ ((A ⋙ F) ⋙ G) := by
      rw [product_composition, Category.assoc]
    _ = G.map (piComparison F (fun n : ℕ => A.obj (op n))) ≫
        G.map (sequentialRightDerivedOneπ (A ⋙ F)) ≫ comparison G (A ⋙ F) := by
      rw [comparison_projection]
    _ = G.map (piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialRightDerivedOneπ (A ⋙ F)) ≫ comparison G (A ⋙ F) := by
      rw [G.map_comp, Category.assoc]
    _ = G.map (F.map (sequentialRightDerivedOneπ A) ≫ comparison F A) ≫
        comparison G (A ⋙ F) := by rw [comparison_projection]
    _ = _ := by simp only [G.map_comp, Category.assoc]; rfl

/-- The inverse composed comparison is the reverse composite of the earned
inverse maps. No inverse is an additional input. -/
theorem comparisonIso_composition_inv (A : ℕᵒᵖ ⥤ C)
    [PreservesLimit (Discrete.functor (fun n : ℕ => A.obj (op n))) F]
    [PreservesLimit (Discrete.functor (fun n : ℕ => (A ⋙ F).obj (op n))) G]
    [PreservesLimit (Discrete.functor (fun n : ℕ => A.obj (op n))) (F ⋙ G)] :
    (comparisonIso (F ⋙ G) A).inv =
      (comparisonIso G (A ⋙ F)).inv ≫ G.map (comparisonIso F A).inv := by
  apply (cancel_mono (comparisonIso (F ⋙ G) A).hom).1
  rw [Iso.inv_hom_id]
  have hF : G.map (comparisonIso F A).inv ≫ G.map (comparison F A) = 𝟙 _ :=
    (G.mapIso (comparisonIso F A)).inv_hom_id
  calc
    𝟙 _ = (comparisonIso G (A ⋙ F)).inv ≫ comparison G (A ⋙ F) :=
      (comparisonIso G (A ⋙ F)).inv_hom_id.symm
    _ = ((comparisonIso G (A ⋙ F)).inv ≫
        (G.map (comparisonIso F A).inv ≫ G.map (comparison F A))) ≫
          comparison G (A ⋙ F) := by rw [hF, Category.comp_id]
    _ = ((comparisonIso G (A ⋙ F)).inv ≫ G.map (comparisonIso F A).inv) ≫
        (G.map (comparison F A) ≫ comparison G (A ⋙ F)) := by simp only [Category.assoc]
    _ = _ := by rw [← comparison_composition]; rfl

end Composition

end CategoryTheory.Limits.SequentialCoefficient
