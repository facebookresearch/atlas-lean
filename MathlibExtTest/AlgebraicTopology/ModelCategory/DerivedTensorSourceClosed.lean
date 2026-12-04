/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceClosedStructure

/-!
# Clients of the produced closed derived tensor

Currying along the formal inverse of an original weak map uses the full derived
internal-Hom parameter map. Uncurrying the complete represented formula cancels
both original replacement comparisons. The arbitrary-localized-arrow client
changes all three Hom variables together.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory MonoidalCategory HomotopicalAlgebra Opposite
open HomotopicalAlgebra.DerivedTensorSource
open scoped MonoidalClosed

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [TensorCriteria C] [SymmetricCategory C] [MonoidalClosed C]
  [IsClosedSymmetricMonoidalModelCategory C]

local notation "γ" => MorphismProperty.Q (weakEquivalences C)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)

example (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
    {A B : C} (f : A ⟶ B) [WeakEquivalence f] (Y Z : Ho)
    (g : letI : MonoidalCategory Ho := MonoidalHo.monoidalCategory q
      (γ).obj A ⊗ Y ⟶ Z) :
    letI : MonoidalCategory Ho := MonoidalHo.monoidalCategory q
    letI : MonoidalClosed Ho := MonoidalHo.monoidalClosed q r
    let e : (γ).obj A ≅ (γ).obj B :=
      Localization.isoOfHom (γ) (weakEquivalences C) f (mem_weakEquivalences f)
    MonoidalClosed.curry ((e.inv ▷ Y) ≫ g) =
      MonoidalClosed.curry g ≫ ((derivedInternalHom q r).map e.inv.op).app Z := by
  let _ : MonoidalCategory Ho := MonoidalHo.monoidalCategory q
  let _ : MonoidalClosed Ho := MonoidalHo.monoidalClosed q r
  let e : (γ).obj A ≅ (γ).obj B :=
    Localization.isoOfHom (γ) (weakEquivalences C) f (mem_weakEquivalences f)
  change MonoidalClosed.curry ((e.inv ▷ Y) ≫ g) =
    MonoidalClosed.curry g ≫ ((derivedInternalHom q r).map e.inv.op).app Z
  rw [← MonoidalClosed.curry_pre_app, MonoidalHo.ihom_pre_eq q r e.inv]
  rfl

example (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
    (X Y Z : C)
    (f : letI : MonoidalCategory Ho := MonoidalHo.monoidalCategory q
      (γ).obj X ⊗ (γ).obj Y ⟶ (γ).obj Z) :
    letI : MonoidalCategory Ho := MonoidalHo.monoidalCategory q
    letI : MonoidalClosed Ho := MonoidalHo.monoidalClosed q r
    MonoidalClosed.uncurry
      ((DerivedTensorSourceAdjunctionSource.qProjectionIso q).inv.app Y ≫
        DerivedTensorSourceAdjunctionSource.originalHomEquiv q r X Y Z
          ((comparison q X Y).inv ≫ f ≫
            (DerivedTensorSourceAdjunctionSource.rProjectionIso r).hom.app Z) ≫
        (homComparison q r X Z).inv) = f := by
  let _ : MonoidalCategory Ho := MonoidalHo.monoidalCategory q
  let _ : MonoidalClosed Ho := MonoidalHo.monoidalClosed q r
  have h := MonoidalHo.curry_eq q r ((γ).obj X) ((γ).obj Y) ((γ).obj Z) f
  rw [DerivedTensorSourceAdjunction.homEquiv_source,
    DerivedTensorSourceAdjunctionSource.representedHomEquiv_apply] at h
  exact (congrArg (fun k => MonoidalClosed.uncurry k) h.symm).trans
    (MonoidalClosed.uncurry_curry f)

example (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
    {X X' Y Y' Z Z' : Ho} (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (g : ((tensor q).obj X').obj Y' ⟶ Z) :
    DerivedTensorSourceAdjunction.homEquiv q r X Y Z'
        (((tensor q).map a).app Y ≫ ((tensor q).obj X').map b ≫ g ≫ c) =
      b ≫ DerivedTensorSourceAdjunction.homEquiv q r X' Y' Z g ≫
        ((derivedInternalHom q r).obj (op X')).map c ≫
        ((derivedInternalHom q r).map a.op).app Z' := by
  rw [DerivedTensorSourceAdjunction.homEquiv_naturality_parameter,
    DerivedTensorSourceAdjunction.homEquiv_naturality_source,
    DerivedTensorSourceAdjunction.homEquiv_naturality_target]
  simp only [Category.assoc]
