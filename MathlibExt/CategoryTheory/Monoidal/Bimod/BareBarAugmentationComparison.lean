/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Bimod.BareBarSimplicialComparison
public import Mathlib.CategoryTheory.Comma.Basic

/-!
# The original bimodule-bar augmentation under the whole carrier comparison

The complete original structured augmentation is forgotten and carried
through the constructed simplicial isomorphism. Its target is still the
original relative tensor, and its degree-zero map is still the original
quotient projection. The resulting augmented-object isomorphism retains
the identity on that target and every original augmentation component.

These are ordinary pointset constructions. No arbitrary balanced-bar
contraction, cofibrancy or weak-augmentation outcome is assumed or concluded.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Bimod.BareBarAugmentationComparison

open CategoryTheory Limits MonoidalCategory Opposite MonObj
open BareBarCarrierGrouping BareBarSimplicialComparison
open scoped Simplicial

private theorem const_hom_ext_zero {C : Type u} [Category.{v} C]
    {S : SimplicialObject C} {X : C}
    {a b : S ⟶ (SimplicialObject.const C).obj X}
    (h : a.app (op ⦋0⦌) = b.app (op ⦋0⦌)) : a = b := by
  apply NatTrans.ext
  funext q
  obtain ⟨q⟩ := q
  let f : op q ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ q 0).op
  have ha := a.naturality f
  have hb := b.naturality f
  simp only [CategoryTheory.Functor.const_obj_map] at ha hb
  exact (cancel_mono (𝟙 X)).mp
    (ha.symm.trans ((congrArg (fun k => S.map f ≫ k) h).trans hb))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable (A B D : Mon C)

/-- Forget the whole actual original augmented bar, retaining its original tensor target. -/
def forgottenAugmented (N : Bimod A B) (M : Bimod B D) :
    SimplicialObject.Augmented C :=
  (SimplicialObject.Augmented.whiskeringObj (Bimod A D) C
    (Bimod.forget (B := D) A)).obj (BareStrictBar.augmented A B D N M)

/-- Forgetting retains the literal original degree-zero quotient projection. -/
theorem forgottenAugmented_zero (N : Bimod A B) (M : Bimod B D) :
    (forgottenAugmented A B D N M).hom.app (op ⦋0⦌) = tensorProjection N M := by
  change ((BareStrictBar.augmented A B D N M).hom.app (op ⦋0⦌)).hom ≫
    𝟙 ((tensorBimod N M).X) = tensorProjection N M
  rw [BareStrictBar.augmented_zero, BareStrictBar.projection_hom]
  exact Category.comp_id _

/-- The ordinary monoidal-bar augmentation is the original full augmentation
through the actual inverse carrier comparison, with the same relative tensor. -/
def monoidalAugmented (N : Bimod A B) (M : Bimod B D) :
    SimplicialObject.Augmented C where
  left := BareBarMonoidalCoefficients.bar A B D N M
  right := (tensorBimod N M).X
  hom := (comparisonIso A B D N M).inv ≫ (forgottenAugmented A B D N M).hom

/-- The whole original relative-tensor target is unchanged. -/
theorem monoidalAugmented_right (N : Bimod A B) (M : Bimod B D) :
    (monoidalAugmented A B D N M).right = (tensorBimod N M).X := rfl

/-- Every augmentation component is the exact original component following
the actual inverse degree comparison. -/
theorem monoidalAugmented_hom_app (N : Bimod A B) (M : Bimod B D)
    (q : SimplexCategoryᵒᵖ) :
    (monoidalAugmented A B D N M).hom.app q =
      (comparisonIso A B D N M).inv.app q ≫
        (forgottenAugmented A B D N M).hom.app q := rfl

/-- The full original zero-degree quotient projection survives the comparison. -/
theorem monoidalAugmented_zero (N : Bimod A B) (M : Bimod B D) :
    (monoidalAugmented A B D N M).hom.app (op ⦋0⦌) = tensorProjection N M := by
  rw [monoidalAugmented_hom_app, comparisonIso_inv_app]
  change (degreeIso A B D N M 0).inv ≫
    (((BareStrictBar.augmented A B D N M).hom.app (op ⦋0⦌)).hom ≫ 𝟙 _) = _
  rw [degreeIso_zero, BareStrictBar.augmented_zero, BareStrictBar.projection_hom]
  change 𝟙 (N.X ⊗ M.X) ≫ (tensorProjection N M ≫ 𝟙 ((tensorBimod N M).X)) =
    tensorProjection N M
  rw [Category.id_comp, Category.comp_id]

/-- The whole augmented-object comparison is constructed with the actual
simplicial carrier comparison and the identity on the original tensor target. -/
def augmentedIso (N : Bimod A B) (M : Bimod B D) :
    forgottenAugmented A B D N M ≅ monoidalAugmented A B D N M :=
  Comma.isoMk (comparisonIso A B D N M) (Iso.refl _) (by
    let a : (forgottenBarFunctor A B D).obj (N, M) ⟶
        (SimplicialObject.const C).obj ((tensorBimod N M).X) :=
      (forgottenAugmented A B D N M).hom
    change (comparisonIso A B D N M).hom ≫ (comparisonIso A B D N M).inv ≫ a =
      a ≫ 𝟙 _
    rw [Iso.hom_inv_id_assoc, Category.comp_id])

/-- The full original simplicial comparison is the augmented isomorphism's left leg. -/
theorem augmentedIso_hom_left (N : Bimod A B) (M : Bimod B D) :
    (augmentedIso A B D N M).hom.left = (comparisonIso A B D N M).hom := rfl

/-- The augmented comparison keeps the literal identity on the original relative tensor. -/
theorem augmentedIso_hom_right (N : Bimod A B) (M : Bimod B D) :
    (augmentedIso A B D N M).hom.right = 𝟙 ((tensorBimod N M).X) := rfl

/-- Both coefficient maps commute with the full original forgotten augmentation. -/
@[reassoc]
theorem forgottenAugmented_naturality {N N' : Bimod A B} {M M' : Bimod B D}
    (f : N ⟶ N') (g : M ⟶ M') :
    (forgottenBarFunctor A B D).map (X := (N, M)) (Y := (N', M')) (f, g) ≫
        (forgottenAugmented A B D N' M').hom =
      (forgottenAugmented A B D N M).hom ≫
        (SimplicialObject.const C).map (tensorMap f g).hom := by
  apply const_hom_ext_zero
  change (((BareStrictBar.barFunctor A B D).map
      (X := (N, M)) (Y := (N', M')) (f, g)).app (op ⦋0⦌)).hom ≫
      (forgottenAugmented A B D N' M').hom.app (op ⦋0⦌) =
    (forgottenAugmented A B D N M).hom.app (op ⦋0⦌) ≫ (tensorMap f g).hom
  rw [sourceParameter_map_app, forgottenAugmented_zero, forgottenAugmented_zero]
  change (f.hom ⊗ₘ g.hom) ≫ tensorProjection N' M' =
    tensorProjection N M ≫ (tensorMap f g).hom
  exact (tensorMap_projection f g).symm

/-- Both coefficient maps commute with every component of the ordinary monoidal augmentation. -/
@[reassoc]
theorem monoidalAugmented_naturality {N N' : Bimod A B} {M M' : Bimod B D}
    (f : N ⟶ N') (g : M ⟶ M') :
    (BareBarMonoidalCoefficients.barFunctor A B D).map
        (X := (N, M)) (Y := (N', M')) (f, g) ≫
          (monoidalAugmented A B D N' M').hom =
      (monoidalAugmented A B D N M).hom ≫
        (SimplicialObject.const C).map (tensorMap f g).hom := by
  apply const_hom_ext_zero
  change ((BareBarMonoidalCoefficients.barFunctor A B D).map
      (X := (N, M)) (Y := (N', M')) (f, g)).app (op ⦋0⦌) ≫
      (monoidalAugmented A B D N' M').hom.app (op ⦋0⦌) =
    (monoidalAugmented A B D N M).hom.app (op ⦋0⦌) ≫ (tensorMap f g).hom
  rw [BareBarMonoidalCoefficients.barFunctor_map_app,
    monoidalAugmented_zero, monoidalAugmented_zero]
  change (f.hom ⊗ₘ g.hom) ≫ tensorProjection N' M' =
    tensorProjection N M ≫ (tensorMap f g).hom
  exact (tensorMap_projection f g).symm

/-- Both original coefficient maps give a morphism of the complete forgotten augmented bar. -/
def forgottenAugmentedMap {N N' : Bimod A B} {M M' : Bimod B D}
    (f : N ⟶ N') (g : M ⟶ M') :
    forgottenAugmented A B D N M ⟶ forgottenAugmented A B D N' M' where
  left := (forgottenBarFunctor A B D).map (X := (N, M)) (Y := (N', M')) (f, g)
  right := (tensorMap f g).hom
  w := forgottenAugmented_naturality A B D f g

/-- Both original coefficient maps give a morphism of the complete monoidal augmented bar. -/
def monoidalAugmentedMap {N N' : Bimod A B} {M M' : Bimod B D}
    (f : N ⟶ N') (g : M ⟶ M') :
    monoidalAugmented A B D N M ⟶ monoidalAugmented A B D N' M' where
  left := (BareBarMonoidalCoefficients.barFunctor A B D).map
    (X := (N, M)) (Y := (N', M')) (f, g)
  right := (tensorMap f g).hom
  w := monoidalAugmented_naturality A B D f g

/-- The complete augmented comparison is natural in both independent coefficient maps. -/
@[reassoc]
theorem augmentedIso_naturality {N N' : Bimod A B} {M M' : Bimod B D}
    (f : N ⟶ N') (g : M ⟶ M') :
    forgottenAugmentedMap A B D f g ≫ (augmentedIso A B D N' M').hom =
      (augmentedIso A B D N M).hom ≫ monoidalAugmentedMap A B D f g := by
  apply Comma.hom_ext
  · exact (functorIso A B D).hom.naturality (show (N, M) ⟶ (N', M') from (f, g))
  · change (tensorMap f g).hom ≫ 𝟙 _ = 𝟙 _ ≫ (tensorMap f g).hom
    rw [Category.comp_id, Category.id_comp]

end Bimod.BareBarAugmentationComparison
