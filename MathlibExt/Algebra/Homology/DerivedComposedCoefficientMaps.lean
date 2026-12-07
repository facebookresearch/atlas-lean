/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.AdjointDerivedComposition

/-!
# Original coefficient maps through native composed derived units

The actual cochain composition isomorphisms commute with original inner and
outer coefficient natural transformations. Native derived coefficient maps
and their original unit factors then give the two coefficient squares for
the constructed composed units.

The native universal composition comparison is consequently natural in each
coefficient position. These equations use the original native cochain and
derived maps; they do not choose output comparison maps or require an
assumed derived naturality square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.DerivedComposedCoefficientMaps

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory E]
  {F F' : C ⥤ D} [F.Additive] [F'.Additive]
  {G G' : D ⥤ E} [G.Additive] [G'.Additive]

@[reassoc]
theorem outer_cochain_square (σ : G ⟶ G') (I : CochainComplex C ℤ) :
    (UnboundedRightDerivedComposition.cochainComposition F G).inv.app I ≫
        (σ.mapHomologicalComplex (ComplexShape.up ℤ)).app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) =
      ((Functor.whiskerLeft F σ).mapHomologicalComplex (ComplexShape.up ℤ)).app I ≫
        (UnboundedRightDerivedComposition.cochainComposition F G').inv.app I := by
  apply HomologicalComplex.hom_ext
  intro i
  change 𝟙 _ ≫ σ.app (F.obj (I.X i)) = σ.app (F.obj (I.X i)) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

@[reassoc]
theorem inner_cochain_square (τ : F ⟶ F') (I : CochainComplex C ℤ) :
    (UnboundedRightDerivedComposition.cochainComposition F G).inv.app I ≫
        (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app I) =
      ((Functor.whiskerRight τ G).mapHomologicalComplex (ComplexShape.up ℤ)).app I ≫
        (UnboundedRightDerivedComposition.cochainComposition F' G).inv.app I := by
  apply HomologicalComplex.hom_ext
  intro i
  change 𝟙 _ ≫ G.map (τ.app (I.X i)) = G.map (τ.app (I.X i)) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- Outer coefficient maps have their actual native unit factor through
the original inner derived value. -/
@[reassoc]
theorem outer_unit_factor (σ : G ⟶ G') (I : CochainComplex C ℤ) :
    (UnboundedRightDerivedComposition.unitNat F G).app I ≫
        (UnboundedRightDerivedNatTrans.map σ).app
          ((UnboundedRightDerived.functor F).obj (DerivedCategory.Q.obj I)) =
      DerivedCategory.Q.map (((Functor.whiskerLeft F σ).mapHomologicalComplex (ComplexShape.up ℤ)).app I) ≫
        (UnboundedRightDerivedComposition.unitNat F G').app I := by
  rw [UnboundedRightDerivedComposition.unitNat_app, UnboundedRightDerivedComposition.unitNat_app]
  rw [(UnboundedRightDerivedNatTrans.map σ).naturality]
  rw [UnboundedRightDerivedNatTrans.unit_factor_assoc]
  rw [← Functor.map_comp_assoc, outer_cochain_square, Functor.map_comp] <;>
    simp only [Category.assoc]

/-- Inner coefficient maps have their original native unit factor before
the actual outer derived functor. -/
@[reassoc]
theorem inner_unit_factor (τ : F ⟶ F') (I : CochainComplex C ℤ) :
    (UnboundedRightDerivedComposition.unitNat F G).app I ≫
        (UnboundedRightDerived.functor G).map
          ((UnboundedRightDerivedNatTrans.map τ).app (DerivedCategory.Q.obj I)) =
      DerivedCategory.Q.map (((Functor.whiskerRight τ G).mapHomologicalComplex (ComplexShape.up ℤ)).app I) ≫
        (UnboundedRightDerivedComposition.unitNat F' G).app I := by
  rw [UnboundedRightDerivedComposition.unitNat_app, UnboundedRightDerivedComposition.unitNat_app]
  rw [← Functor.map_comp, UnboundedRightDerivedNatTrans.unit_factor, Functor.map_comp]
  rw [← (UnboundedRightDerived.unitNat G).naturality_assoc
    ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app I)]
  rw [← Functor.map_comp_assoc, inner_cochain_square, Functor.map_comp] <;>
    simp only [Category.assoc]

/-- Native uniqueness gives naturality of the actual comparison in the
outer coefficient position. -/
@[reassoc]
theorem comparison_outer_naturality (σ : G ⟶ G') :
    AdjointDerivedComposition.comparison (F := F) G ≫
        Functor.whiskerLeft (UnboundedRightDerived.functor F) (UnboundedRightDerivedNatTrans.map σ) =
      UnboundedRightDerivedNatTrans.map (Functor.whiskerLeft F σ) ≫
        AdjointDerivedComposition.comparison (F := F) G' := by
  apply (UnboundedRightDerived.functor (F ⋙ G)).rightDerived_ext
    (UnboundedRightDerived.unitNat (F ⋙ G)) (UnboundedInjectiveModels.W (C := C))
    (UnboundedRightDerivedComposition.compound F G')
  ext I
  change UnboundedRightDerived.unit (F ⋙ G) I ≫
      ((AdjointDerivedComposition.comparison (F := F) G).app (DerivedCategory.Q.obj I) ≫
        (UnboundedRightDerivedNatTrans.map σ).app
          ((UnboundedRightDerived.functor F).obj (DerivedCategory.Q.obj I))) = _
  calc
    _ = (UnboundedRightDerivedComposition.unitNat F G).app I ≫
        (UnboundedRightDerivedNatTrans.map σ).app
          ((UnboundedRightDerived.functor F).obj (DerivedCategory.Q.obj I)) := by
      rw [← Category.assoc]
      exact congrArg (fun f => f ≫ _) (NatTrans.congr_app
        (AdjointDerivedComposition.unit_comparisonNat (F := F) G) I)
    _ = DerivedCategory.Q.map
        (((Functor.whiskerLeft F σ).mapHomologicalComplex (ComplexShape.up ℤ)).app I) ≫
        (UnboundedRightDerivedComposition.unitNat F G').app I := outer_unit_factor σ I
    _ = _ := by
      rw [← Category.assoc, UnboundedRightDerivedNatTrans.unit_factor,
        Category.assoc]
      rw [NatTrans.congr_app (AdjointDerivedComposition.unit_comparisonNat (F := F) G') I]

/-- The same native uniqueness gives naturality in the inner coefficient
position, with the original mapped coefficient natural transformation. -/
@[reassoc]
theorem comparison_inner_naturality (τ : F ⟶ F') :
    AdjointDerivedComposition.comparison (F := F) G ≫
        Functor.whiskerRight (UnboundedRightDerivedNatTrans.map τ) (UnboundedRightDerived.functor G) =
      UnboundedRightDerivedNatTrans.map (Functor.whiskerRight τ G) ≫
        AdjointDerivedComposition.comparison (F := F') G := by
  apply (UnboundedRightDerived.functor (F ⋙ G)).rightDerived_ext
    (UnboundedRightDerived.unitNat (F ⋙ G)) (UnboundedInjectiveModels.W (C := C))
    (UnboundedRightDerivedComposition.compound F' G)
  ext I
  change UnboundedRightDerived.unit (F ⋙ G) I ≫
      ((AdjointDerivedComposition.comparison (F := F) G).app (DerivedCategory.Q.obj I) ≫
        (UnboundedRightDerived.functor G).map
          ((UnboundedRightDerivedNatTrans.map τ).app (DerivedCategory.Q.obj I))) = _
  calc
    _ = (UnboundedRightDerivedComposition.unitNat F G).app I ≫
        (UnboundedRightDerived.functor G).map
          ((UnboundedRightDerivedNatTrans.map τ).app (DerivedCategory.Q.obj I)) := by
      rw [← Category.assoc]
      exact congrArg (fun f => f ≫ _) (NatTrans.congr_app
        (AdjointDerivedComposition.unit_comparisonNat (F := F) G) I)
    _ = DerivedCategory.Q.map
        (((Functor.whiskerRight τ G).mapHomologicalComplex (ComplexShape.up ℤ)).app I) ≫
        (UnboundedRightDerivedComposition.unitNat F' G).app I := inner_unit_factor τ I
    _ = _ := by
      rw [← Category.assoc, UnboundedRightDerivedNatTrans.unit_factor,
        Category.assoc]
      rw [NatTrans.congr_app (AdjointDerivedComposition.unit_comparisonNat (F := F') G) I]

end CochainComplex.DerivedComposedCoefficientMaps
