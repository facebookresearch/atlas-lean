/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.CGWH.LocalizedProduct
public import MathlibExt.Topology.Category.CGWH.Point
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided

/-!
# Coherence for the descended CGWH product

Use the original point-set products and the native point to supply Mathlib's monoidal
localization. Its checked associator, unitors and braiding act in the original product
charts. A natural isomorphism compares its tensor with the explicit binary product lift.
No product universal property in the localization is used or asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory BraidedCategory

namespace CGWH

local notation "W" => CGWH.weakHomotopyEquivalences

/-- Use the literal native point and selected point-set binary products. -/
@[instance_reducible]
def pointProductCartesian : CartesianMonoidalCategory CGWH.{u, v} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨asEmptyCone CGWH.point, CGWH.point_isTerminal⟩
    (fun A B => getLimitCone (Limits.pair A B))

attribute [local instance] pointProductCartesian

/-- Both maps of the point-set tensor are the actual binary product map. -/
theorem pointProduct_tensorHom {X Y X' Y' : CGWH.{u, v}} (f : X ⟶ X') (g : Y ⟶ Y') :
    f ⊗ₘ g = Limits.prod.map f g := by
  apply Limits.prod.hom_ext
  · exact (CartesianMonoidalCategory.tensorHom_fst f g).trans (Limits.prod.map_fst f g).symm
  · exact (CartesianMonoidalCategory.tensorHom_snd f g).trans (Limits.prod.map_snd f g).symm

local instance : BraidedCategory CGWH.{u, v} := BraidedCategory.ofCartesianMonoidalCategory

private theorem pointProduct_fst (X Y : CGWH.{u, v}) :
    CartesianMonoidalCategory.fst X Y = (Limits.prod.fst : X ⨯ Y ⟶ X) := rfl

private theorem pointProduct_snd (X Y : CGWH.{u, v}) :
    CartesianMonoidalCategory.snd X Y = (Limits.prod.snd : X ⨯ Y ⟶ Y) := rfl

private theorem pointProduct_associator (X Y Z : CGWH.{u, v}) :
    (α_ X Y Z).hom = (Limits.prod.associator X Y Z).hom := by
  refine Limits.prod.hom_ext ?_ (Limits.prod.hom_ext ?_ ?_)
  · have h := CartesianMonoidalCategory.associator_hom_fst X Y Z
    simp only [pointProduct_fst] at h
    exact h.trans (Limits.prod.lift_fst _ _).symm
  · have h := CartesianMonoidalCategory.associator_hom_snd_fst X Y Z
    simp only [pointProduct_fst, pointProduct_snd] at h
    have k : (Limits.prod.associator X Y Z).hom ≫ Limits.prod.snd ≫ Limits.prod.fst =
        Limits.prod.fst ≫ Limits.prod.snd :=
      (Limits.prod.lift_snd_assoc _ _ _).trans (Limits.prod.lift_fst _ _)
    exact (Category.assoc _ _ _).trans (h.trans (k.symm.trans (Category.assoc _ _ _).symm))
  · have h := CartesianMonoidalCategory.associator_hom_snd_snd X Y Z
    simp only [pointProduct_snd] at h
    have k : (Limits.prod.associator X Y Z).hom ≫ Limits.prod.snd ≫ Limits.prod.snd =
        Limits.prod.snd :=
      (Limits.prod.lift_snd_assoc _ _ _).trans (Limits.prod.lift_snd _ _)
    exact (Category.assoc _ _ _).trans (h.trans (k.symm.trans (Category.assoc _ _ _).symm))

private theorem pointProduct_braiding (X Y : CGWH.{u, v}) :
    (β_ X Y).hom = (Limits.prod.braiding X Y).hom := by
  apply Limits.prod.hom_ext
  · have h := CartesianMonoidalCategory.braiding_hom_fst X Y
    simp only [pointProduct_fst, pointProduct_snd] at h
    exact h.trans (by simp [Limits.prod.braiding])
  · have h := CartesianMonoidalCategory.braiding_hom_snd X Y
    simp only [pointProduct_fst, pointProduct_snd] at h
    exact h.trans (by simp [Limits.prod.braiding])

open scoped CGWH.modelCategory in
/-- Native weak equivalences are closed under both whiskerings of the selected tensor. -/
theorem pointProduct_isMonoidal : (W : MorphismProperty CGWH.{u, v}).IsMonoidal := by
  let _ : (W : MorphismProperty CGWH.{u, v}).IsMultiplicative := inferInstanceAs
    ((HomotopicalAlgebra.weakEquivalences CGWH.{u, v}).IsMultiplicative)
  refine MorphismProperty.IsMonoidal.mk' _ fun f g hf hg => ?_
  rw [pointProduct_tensorHom]
  exact prod_map_mem_weakHomotopyEquivalences f g hf hg

attribute [local instance] pointProduct_isMonoidal

/-- The chosen point is already the unit of the original point-set tensor. -/
abbrev pointProductUnitChart {D : Type uD} [Category.{vD} D] (loc : CGWH.{u, v} ⥤ D) :
    loc.obj (𝟙_ CGWH.{u, v}) ≅ loc.obj CGWH.point := Iso.refl _

variable {D : Type uD} [Category.{vD} D] (loc : CGWH.{u, v} ⥤ D)
  [loc.IsLocalization (W : MorphismProperty CGWH.{u, v})]

local notation "eps" => pointProductUnitChart loc

/-- The localization with the descended tensor and the image of the original CGWH point. -/
abbrev LocalizedPointProductCategory :=
  LocalizedMonoidal loc (CGWH.weakHomotopyEquivalences.{u, v}) eps

/-- The original localization functor with its descended tensor. -/
abbrev pointProductLocalization : CGWH.{u, v} ⥤ LocalizedPointProductCategory loc :=
  Localization.Monoidal.toMonoidalCategory loc (CGWH.weakHomotopyEquivalences.{u, v}) eps

local notation "L" => pointProductLocalization loc

/-- The exact tensor chart, whose target is the original selected point-set product. -/
abbrev localizedPointProductChart (X Y : CGWH.{u, v}) :
    (L).obj X ⊗ (L).obj Y ≅ (L).obj (X ⨯ Y) :=
  Localization.Monoidal.μ loc W eps X Y

local notation "mu" => localizedPointProductChart loc

/-- The actual monoidal localization tensor is a lift of the literal product bifunctor. -/
def productTensorFac : (L).prod (L) ⋙ tensor (LocalizedPointProductCategory loc) ≅
    pointSetProduct ⋙ (L) :=
  NatIso.ofComponents (fun X => (mu) X.1 X.2) (fun f => by
    have h := Functor.Monoidal.map_tensor (L) f.1 f.2
    change (L).map (f.1 ⊗ₘ f.2) = (mu _ _).inv ≫
      ((L).map f.1 ⊗ₘ (L).map f.2) ≫ (mu _ _).hom at h
    rw [pointProduct_tensorHom] at h
    change ((L).map f.1 ⊗ₘ (L).map f.2) ≫ (mu _ _).hom =
      (mu _ _).hom ≫ (L).map (Limits.prod.map f.1 f.2)
    rw [h, Iso.hom_inv_id_assoc])

/-- Compare the literal binary product lift and the coherent tensor on the same localization. -/
def localizedPointSetProductIsoTensor : localizedPointSetProduct (L) ≅
    tensor (LocalizedPointProductCategory loc) := by
  letI : Localization.Lifting ((L).prod (L)) ((W).prod (W)) (pointSetProduct ⋙ (L))
      (tensor (LocalizedPointProductCategory loc)) := ⟨productTensorFac loc⟩
  exact Localization.liftNatIso ((L).prod (L)) ((W).prod (W))
    (pointSetProduct ⋙ (L)) (pointSetProduct ⋙ (L)) (localizedPointSetProduct (L))
    (tensor (LocalizedPointProductCategory loc)) (Iso.refl (pointSetProduct ⋙ (L)))

/-- The comparison of the two lifts uses the same original product factorization, not a
new choice of a map to the point-set product. -/
theorem localizedPointSetProductIsoTensor_chart (X Y : CGWH.{u, v}) :
    (localizedPointSetProductIsoTensor loc).hom.app ((L).obj X, (L).obj Y) ≫ (mu X Y).hom =
      (localizedPointSetProductFac (L)).hom.app (X, Y) := by
  let _ : Localization.Lifting ((L).prod (L)) ((W).prod (W)) (pointSetProduct ⋙ (L))
      (tensor (LocalizedPointProductCategory loc)) := ⟨productTensorFac loc⟩
  have h := Localization.liftNatTrans_app ((L).prod (L)) ((W).prod (W))
    (pointSetProduct ⋙ (L)) (pointSetProduct ⋙ (L)) (localizedPointSetProduct (L))
    (tensor (LocalizedPointProductCategory loc)) (𝟙 _) (X, Y)
  change (localizedPointSetProductIsoTensor loc).hom.app ((L).obj X, (L).obj Y) =
    (localizedPointSetProductFac (L)).hom.app (X, Y) ≫ 𝟙 _ ≫ (mu X Y).inv at h
  rw [h, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The associator in the tensor charts is the original CGWH product associator. -/
theorem localizedPointProduct_associator (X Y Z : CGWH.{u, v}) :
    (α_ ((L).obj X) ((L).obj Y) ((L).obj Z)).hom =
      ((mu X Y).hom ⊗ₘ 𝟙 _) ≫ (mu (X ⨯ Y) Z).hom ≫
        (L).map (Limits.prod.associator X Y Z).hom ≫
        (mu X (Y ⨯ Z)).inv ≫ (𝟙 _ ⊗ₘ (mu Y Z).inv) := by
  have h := Localization.Monoidal.associator_hom_app loc W eps X Y Z
  rw [pointProduct_associator] at h
  exact h

/-- The localized left unitor is read as the original second projection. -/
theorem localizedPointProduct_leftUnitor (X : CGWH.{u, v}) :
    (λ_ ((L).obj X)).hom = (mu CGWH.point X).hom ≫
      (L).map (Limits.prod.snd : CGWH.point ⨯ X ⟶ X) := by
  have h := Localization.Monoidal.leftUnitor_hom_app loc W eps X
  rw [CartesianMonoidalCategory.leftUnitor_hom, pointProduct_snd] at h
  change (λ_ ((L).obj X)).hom =
    (𝟙 ((L).obj CGWH.point) ▷ (L).obj X) ≫ (mu CGWH.point X).hom ≫ (L).map Limits.prod.snd at h
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

/-- The localized right unitor is read as the original first projection. -/
theorem localizedPointProduct_rightUnitor (X : CGWH.{u, v}) :
    (ρ_ ((L).obj X)).hom = (mu X CGWH.point).hom ≫
      (L).map (Limits.prod.fst : X ⨯ CGWH.point ⟶ X) := by
  have h := Localization.Monoidal.rightUnitor_hom_app loc W eps X
  rw [CartesianMonoidalCategory.rightUnitor_hom, pointProduct_fst] at h
  change (ρ_ ((L).obj X)).hom =
    ((L).obj X ◁ 𝟙 ((L).obj CGWH.point)) ≫ (mu X CGWH.point).hom ≫ (L).map Limits.prod.fst at h
  rw [whiskerLeft_id, Category.id_comp] at h
  exact h

/-- The localized braiding in the tensor charts is the original product swap. -/
theorem localizedPointProduct_braiding (X Y : CGWH.{u, v}) :
    (β_ ((L).obj X) ((L).obj Y)).hom = (mu X Y).hom ≫
      (L).map (Limits.prod.braiding X Y).hom ≫ (mu Y X).inv := by
  have h := Localization.Monoidal.β_hom_app loc W eps X Y
  rw [pointProduct_braiding] at h
  exact h

/-- The braided structure determined by the original native point-set product. -/
noncomputable scoped instance instBraidedLocalizedPointProduct :
    BraidedCategory (LocalizedPointProductCategory loc) := by
  unfold LocalizedPointProductCategory
  infer_instance

end CGWH
