/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod

/-!
# The cartesian prelax functor and unit data of a cubical functor

The chosen cartesian product data of a cubical functor: the prelax functor on
`A × B`, the identity comparison `productMapId`, the composite comparison
`productMapComp`, and the two unit laws these satisfy. No bundled
pseudofunctor is assembled here, and the associativity law is not proved.

Context: Gurski Definition 5.2.1 and Proposition 5.2.2. The one-cell map first
uses the second-variable strict functor and then the first-variable strict
functor. The mixed comparison is the given positive interchanger, retaining
all of its naturality and additivity data.
-/

@[expose] public section

namespace CategoryTheory.Gray.CubicalData

open Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]
  {obj : A → B → C} (F : CubicalData A B C obj)

/-- The full one-cell image, in the source's second-variable-first convention. -/
def productMap {p q : A × B} (f : p ⟶ q) : obj p.1 p.2 ⟶ obj q.1 q.2 :=
  (F.right p.1).map f.2 ≫ (F.left q.2).map f.1

/-- The original two-cell images, pasted with their actual strict axis functors. -/
def productMap₂ {p q : A × B} {f g : p ⟶ q} (α : f ⟶ g) :
    F.productMap f ⟶ F.productMap g :=
  ((F.right p.1).map₂ α.2 ▷ (F.left q.2).map f.1) ≫
    ((F.right p.1).map g.2 ◁ (F.left q.2).map₂ α.1)

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- Identity two-cells are preserved by the complete product image. -/
theorem productMap₂_id {p q : A × B} (f : p ⟶ q) :
    F.productMap₂ (𝟙 f) = 𝟙 (F.productMap f) := by
  simp [productMap₂, productMap]

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- Vertical composition is preserved through the native whiskering exchange. -/
theorem productMap₂_comp {p q : A × B} {f g h : p ⟶ q}
    (α : f ⟶ g) (β : g ⟶ h) :
    F.productMap₂ (α ≫ β) = F.productMap₂ α ≫ F.productMap₂ β := by
  change ((F.right p.1).map₂ (α.2 ≫ β.2) ▷ (F.left q.2).map f.1) ≫
      ((F.right p.1).map h.2 ◁ (F.left q.2).map₂ (α.1 ≫ β.1)) =
    (((F.right p.1).map₂ α.2 ▷ (F.left q.2).map f.1) ≫
      ((F.right p.1).map g.2 ◁ (F.left q.2).map₂ α.1)) ≫
    (((F.right p.1).map₂ β.2 ▷ (F.left q.2).map g.1) ≫
      ((F.right p.1).map h.2 ◁ (F.left q.2).map₂ β.1))
  simp only [StrictFunctor.map₂_comp, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc]

/-- The full hom-functor part of the cubical product construction. -/
def productPrelax : PrelaxFunctor (A × B) C where
  obj p := obj p.1 p.2
  map := F.productMap
  map₂ := F.productMap₂
  map₂_id := F.productMap₂_id
  map₂_comp := F.productMap₂_comp

omit [Bicategory.Strict A] [Bicategory.Strict B] in
/-- Normality preserves the entire identity one-cell on the product. -/
theorem productMap_id (p : A × B) :
    F.productMap (𝟙 p) = 𝟙 (obj p.1 p.2) := by
  change (F.right p.1).map (𝟙 p.2) ≫ (F.left p.2).map (𝟙 p.1) = _
  rw [StrictFunctor.map_id, StrictFunctor.map_id, Bicategory.Strict.id_comp]

/-- The normal unit comparison from the given strict axis functors. -/
def productMapId (p : A × B) :
    F.productMap (𝟙 p) ≅ 𝟙 (obj p.1 p.2) :=
  eqToIso (F.productMap_id p)

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- Composite expansion on primitive axis arrows, so substitution in either
  axis also substitutes in the complete equality's declared type. -/
theorem axisMap_comp_eq {a a' a'' : A} {b b' b'' : B}
    (f₁ : a ⟶ a') (g₁ : a' ⟶ a'') (f₂ : b ⟶ b') (g₂ : b' ⟶ b'') :
    (F.right a).map (f₂ ≫ g₂) ≫ (F.left b'').map (f₁ ≫ g₁) =
      ((F.right a).map f₂ ≫ (F.right a).map g₂) ≫
        ((F.left b'').map f₁ ≫ (F.left b'').map g₁) := by
  rw [StrictFunctor.map_comp, StrictFunctor.map_comp]

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- The expansion Iso keeps primitive axis arguments in its generated proof
  constants, including when a product arrow is itself a composite. -/
def axisMapCompIso {a a' a'' : A} {b b' b'' : B}
    (f₁ : a ⟶ a') (g₁ : a' ⟶ a'') (f₂ : b ⟶ b') (g₂ : b' ⟶ b'') :
    (F.right a).map (f₂ ≫ g₂) ≫ (F.left b'').map (f₁ ≫ g₁) ≅
      ((F.right a).map f₂ ≫ (F.right a).map g₂) ≫
        ((F.left b'').map f₁ ≫ (F.left b'').map g₁) :=
  eqToIso (F.axisMap_comp_eq f₁ g₁ f₂ g₂)

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- The composite expansion with both endpoints expressed in their actual
  axis-image carriers. -/
theorem productMap_comp_point_eq {p q r : A × B} (f : p ⟶ q) (g : q ⟶ r) :
    (F.right p.1).map (f ≫ g).2 ≫ (F.left r.2).map (f ≫ g).1 =
      ((F.right p.1).map f.2 ≫ (F.right p.1).map g.2) ≫
        ((F.left r.2).map f.1 ≫ (F.left r.2).map g.1) := by
  exact F.axisMap_comp_eq f.1 g.1 f.2 g.2

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- Expand a composite one-cell into the four original axis images. -/
theorem productMap_comp_eq {p q r : A × B} (f : p ⟶ q) (g : q ⟶ r) :
    F.productMap (f ≫ g) =
      ((F.right p.1).map f.2 ≫ (F.right p.1).map g.2) ≫
        ((F.left r.2).map f.1 ≫ (F.left r.2).map g.1) := by
  exact F.productMap_comp_point_eq f g

/-- The composite comparison uses exactly the given positive mixed interchanger. -/
def productMapComp {p q r : A × B} (f : p ⟶ q) (g : q ⟶ r) :
    F.productMap (f ≫ g) ≅ F.productMap f ≫ F.productMap g :=
  F.axisMapCompIso f.1 g.1 f.2 g.2 ≪≫
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso (F.γ f.1 g.2) _) ≪≫
    (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm)

/-- The left identity comparison is exactly equality transport, using the
  source's identity condition on the positive interchanger. -/
theorem productMapComp_id_left {p q : A × B} (g : p ⟶ q) (hF : IsCubical F) :
    F.productMapComp (𝟙 p) g =
      eqToIso ((congrArg (fun t : p ⟶ q => F.productMap t)
        (Bicategory.Strict.id_comp g)).trans
          (show F.productMap (𝟙 p) ≫ F.productMap g = F.productMap g from by
            rw [F.productMap_id, Bicategory.Strict.id_comp]).symm) := by
  have hΓ : F.γ (𝟙 p.1) g.2 = eqToIso (by simp) := by
    apply Iso.ext
    exact hF.γ_id_left g.2
  dsimp only [productMapComp, productMap]
  conv_lhs =>
    pattern F.γ _ _
    change F.γ (𝟙 p.1) g.2
    rw [hΓ]
  apply Iso.ext
  with_unfolding_all
    simp only [axisMapCompIso, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight, eqToHom_trans]
  with_unfolding_all rfl

/-- The right identity comparison retains the source's second unit condition
  on the positive interchanger. -/
theorem productMapComp_id_right {p q : A × B} (f : p ⟶ q) (hF : IsCubical F) :
    F.productMapComp f (𝟙 q) =
      eqToIso ((congrArg (fun t : p ⟶ q => F.productMap t)
        (Bicategory.Strict.comp_id f)).trans
          (show F.productMap f ≫ F.productMap (𝟙 q) = F.productMap f from by
            rw [F.productMap_id, Bicategory.Strict.comp_id]).symm) := by
  have hΓ : F.γ f.1 (𝟙 q.2) = eqToIso (by simp) := by
    apply Iso.ext
    exact hF.γ_id_right f.1 q.2
  dsimp only [productMapComp, productMap]
  conv_lhs =>
    pattern F.γ _ _
    change F.γ f.1 (𝟙 q.2)
    rw [hΓ]
  apply Iso.ext
  with_unfolding_all
    simp only [axisMapCompIso, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight, eqToHom_trans]
  with_unfolding_all rfl

/-- The complete left unitor equation required by the product pseudofunctor. -/
theorem productMap₂_left_unitor {p q : A × B} (f : p ⟶ q) (hF : IsCubical F) :
    F.productMap₂ (λ_ f).hom =
      (F.productMapComp (𝟙 p) f).hom ≫
        (F.productMapId p).hom ▷ F.productMap f ≫ (λ_ (F.productMap f)).hom := by
  rw [Bicategory.Strict.leftUnitor_eqToIso]
  change F.productPrelax.map₂ (eqToHom (Bicategory.Strict.id_comp f)) = _
  rw [PrelaxFunctor.map₂_eqToHom]
  rw [F.productMapComp_id_left f hF]
  simp only [productMapId, Bicategory.Strict.leftUnitor_eqToIso,
    eqToIso.hom, Bicategory.eqToHom_whiskerRight, eqToHom_trans]
  rfl

/-- The complete right unitor equation required by the product pseudofunctor. -/
theorem productMap₂_right_unitor {p q : A × B} (f : p ⟶ q) (hF : IsCubical F) :
    F.productMap₂ (ρ_ f).hom =
      (F.productMapComp f (𝟙 q)).hom ≫
        F.productMap f ◁ (F.productMapId q).hom ≫ (ρ_ (F.productMap f)).hom := by
  rw [Bicategory.Strict.rightUnitor_eqToIso]
  change F.productPrelax.map₂ (eqToHom (Bicategory.Strict.comp_id f)) = _
  rw [PrelaxFunctor.map₂_eqToHom]
  rw [F.productMapComp_id_right f hF]
  simp only [productMapId, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, Bicategory.whiskerLeft_eqToHom, eqToHom_trans]
  rfl

end CategoryTheory.Gray.CubicalData
