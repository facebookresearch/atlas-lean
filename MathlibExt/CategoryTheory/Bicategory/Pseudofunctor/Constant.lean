/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Bicategory.Product
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Pair
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.IconStrongTransformation
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.PointwiseInverse
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport

/-!
# Actual constant pseudofunctors and their images

The canonical product section supplies the constant pseudofunctor,
including its actual identity and composition constraints. A supplied
pseudofunctor's own identity comparison gives a whole icon from its
image to the constant at the mapped object. The checked icon gives an
adjoint equivalence with identity components and full two-cell naturality.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uB vB wB uC vC wC uD vD wD

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable (B : Type uB) [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- The actual canonical constant pseudofunctor retains its original product-section constraints. -/
def constant (c : C) : B ⥤ᵖ C :=
  (Bicategory.Prod.sectR c B).toPseudofunctor.comp (Bicategory.Prod.fst C B).toPseudofunctor

theorem constant_obj (c : C) (a : B) : (constant B c).obj a = c := rfl
theorem constant_map (c : C) {a b : B} (f : a ⟶ b) : (constant B c).map f = 𝟙 c := rfl
theorem constant_map₂ (c : C) {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    (constant B c).map₂ η = 𝟙 (𝟙 c) := rfl

/-- The complete constant pseudofunctor has the actual identity unit comparison. -/
theorem constant_mapId (c : C) (a : B) : (constant B c).mapId a = Iso.refl (𝟙 c) := by
  apply Iso.ext
  change 𝟙 (𝟙 c) ≫ 𝟙 (𝟙 c) = 𝟙 (𝟙 c)
  exact Category.id_comp _

/-- Its actual compositor is the original right unitor of the identity one-cell. -/
theorem constant_mapComp (c : C) {a b d : B} (f : a ⟶ b) (g : b ⟶ d) :
    (constant B c).mapComp f g = (ρ_ (𝟙 c)).symm := by
  apply Iso.ext
  change (ρ_ (𝟙 c)).inv ≫ 𝟙 (𝟙 c ≫ 𝟙 c) = (ρ_ (𝟙 c)).inv
  exact Category.comp_id _

/-- Pairing the actual constant with the identity keeps the entire original left-fixed product
section. -/
theorem constant_pair_id (c : C) :
    pair (constant B c) (Pseudofunctor.id B) = (Bicategory.Prod.sectR c B).toPseudofunctor := by
  refine Pseudofunctor.ext' rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext
    · change ((constant B c).mapId a).hom = 𝟙 (𝟙 c)
      rw [constant_mapId]
      rfl
    · rfl
  · intro a b d f g
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext
    · change ((constant B c).mapComp f g).hom = (ρ_ (𝟙 c)).inv
      rw [constant_mapComp]
      rfl
    · rfl

/-- Pairing the identity with the same actual constant keeps the entire opposite product section. -/
theorem id_pair_constant (c : C) :
    pair (Pseudofunctor.id B) (constant B c) = (Bicategory.Prod.sectL B c).toPseudofunctor := by
  refine Pseudofunctor.ext' rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext
    · rfl
    · change ((constant B c).mapId a).hom = 𝟙 (𝟙 c)
      rw [constant_mapId]
      rfl
  · intro a b d f g
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext
    · rfl
    · change ((constant B c).mapComp f g).hom = (λ_ (𝟙 c)).inv
      rw [constant_mapComp]
      change (ρ_ (𝟙 c)).inv = (λ_ (𝟙 c)).inv
      cat_disch

variable {B}
  {D : Type uD} [Bicategory.{wD, vD} D]
  (K : C ⥤ᵖ D) (c : C)

/-- The original identity-image compositor retains both mapped identity caps. -/
theorem constantIdentity_composition :
    (K.mapId c).hom ≫ (ρ_ (𝟙 (K.obj c))).inv =
      (K.map₂ (ρ_ (𝟙 c)).inv ≫ (K.mapComp (𝟙 c) (𝟙 c)).hom) ≫
        (K.mapId c).hom ▷ K.map (𝟙 c) ≫ 𝟙 (K.obj c) ◁ (K.mapId c).hom := by
  rw [K.mapComp_id_right_hom]
  have hc : K.map₂ (ρ_ (𝟙 c)).inv ≫ K.map₂ (ρ_ (𝟙 c)).hom = 𝟙 _ :=
    (K.map₂Iso (ρ_ (𝟙 c))).inv_hom_id
  simp only [Category.assoc]
  rw [← Category.assoc (K.map₂ (ρ_ (𝟙 c)).inv) (K.map₂ (ρ_ (𝟙 c)).hom),
    hc, Category.id_comp]
  have hx := Bicategory.whisker_exchange (K.mapId c).hom (K.mapId c).inv
  rw [← Category.assoc (K.map (𝟙 c) ◁ (K.mapId c).inv)
    ((K.mapId c).hom ▷ K.map (𝟙 c)), hx]
  simp only [Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.comp_id]
  exact Bicategory.rightUnitor_inv_naturality (K.mapId c).hom

/-- The actual image of the constant is indexed by its same mapped object function. -/
def constantImageSource : WithObjects (fun _ : B => K.obj c) where
  functor := (constant B c).comp K
  obj_eq := rfl

/-- The actual target constant uses precisely that same mapped object. -/
def constantImageTarget : WithObjects (fun _ : B => K.obj c) where
  functor := constant B (K.obj c)
  obj_eq := rfl

/-- The pseudofunctor's original identity comparison is the complete Hom natural Iso of the image
constant. -/
def constantImageHomIso (a b : B) :
    (constantImageSource K c).homFunctor a b ≅ (constantImageTarget K c).homFunctor a b :=
  NatIso.ofComponents (fun _ => K.mapId c) (by
    intro f g η
    change K.map₂ (𝟙 (𝟙 c)) ≫ (K.mapId c).hom = (K.mapId c).hom ≫ 𝟙 (𝟙 (K.obj c))
    rw [K.map₂_id, Category.id_comp, Category.comp_id])

/-- The same Hom comparison retains the exact original mapped identity at every supplied
one-cell. -/
theorem constantImageHomIso_app {a b : B} (f : a ⟶ b) :
    (constantImageHomIso K c a b).app f = K.mapId c := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual mapped unit and target constant unit satisfy the whole icon identity equation. -/
theorem constantImage_unit (a : B) :
    (constantImageHomIso K c a a).hom.app (𝟙 a) ≫ ((constantImageTarget K c).unit a).hom =
      ((constantImageSource K c).unit a).hom := by
  change (K.mapId c).hom ≫ ((constant B (K.obj c)).mapId a).hom =
    K.map₂ ((constant B c).mapId a).hom ≫ (K.mapId c).hom
  have ht := congrArg (fun i : 𝟙 (K.obj c) ≅ 𝟙 (K.obj c) => (K.mapId c).hom ≫ i.hom)
    (constant_mapId B (K.obj c) a)
  have hs := congrArg (fun i : 𝟙 c ≅ 𝟙 c => K.map₂ i.hom ≫ (K.mapId c).hom)
    (constant_mapId B c a)
  have hi := congrArg (fun t : K.map (𝟙 c) ⟶ K.map (𝟙 c) => t ≫ (K.mapId c).hom)
    (K.map₂_id (𝟙 c))
  exact (ht.trans (Category.comp_id _)).trans
    ((hs.trans (hi.trans (Category.id_comp _))).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The pseudofunctor's original right-unitor axiom proves the complete image-constant compositor
equation. -/
theorem constantImage_composition {a b d : B} (f : a ⟶ b) (g : b ⟶ d) :
    (constantImageHomIso K c a d).hom.app (f ≫ g) ≫
        ((constantImageTarget K c).compositor f g).hom =
      ((constantImageSource K c).compositor f g).hom ≫
        (constantImageHomIso K c a b).hom.app f ▷
          ((constantImageSource K c).homFunctor b d).obj g ≫
          ((constantImageTarget K c).homFunctor a b).obj f ◁
            (constantImageHomIso K c b d).hom.app g := by
  let eT : 𝟙 (K.obj c) ≅ 𝟙 (K.obj c) ≫ 𝟙 (K.obj c) :=
    (constant B (K.obj c)).mapComp f g
  let eS : K.map (𝟙 c) ≅ K.map (𝟙 c) ≫ K.map (𝟙 c) :=
    K.map₂Iso ((constant B c).mapComp f g) ≪≫ K.mapComp (𝟙 c) (𝟙 c)
  have ht : eT = (ρ_ (𝟙 (K.obj c))).symm := constant_mapComp B (K.obj c) f g
  have hs : eS = K.map₂Iso ((ρ_ (𝟙 c)).symm) ≪≫ K.mapComp (𝟙 c) (𝟙 c) :=
    congrArg (fun i : 𝟙 c ≅ 𝟙 c ≫ 𝟙 c =>
      K.map₂Iso i ≪≫ K.mapComp (𝟙 c) (𝟙 c))
      (constant_mapComp B c f g)
  change (K.mapId c).hom ≫ eT.hom = eS.hom ≫
      (K.mapId c).hom ▷ K.map (𝟙 c) ≫ 𝟙 (K.obj c) ◁ (K.mapId c).hom
  exact (congrArg (fun i : 𝟙 (K.obj c) ≅ 𝟙 (K.obj c) ≫ 𝟙 (K.obj c) =>
      (K.mapId c).hom ≫ i.hom) ht).trans
    ((constantIdentity_composition K c).trans
      (congrArg (fun i : K.map (𝟙 c) ≅ K.map (𝟙 c) ≫ K.map (𝟙 c) =>
        i.hom ≫ (K.mapId c).hom ▷ K.map (𝟙 c) ≫
          𝟙 (K.obj c) ◁ (K.mapId c).hom) hs.symm))

/-- The original identity comparisons form a checked whole icon between both actual constant
functors. -/
def constantImageIcon :
    Icon (constantImageSource (B := B) K c) (constantImageTarget (B := B) K c) where
  homIso := constantImageHomIso K c
  unit := constantImage_unit K c
  composition := constantImage_composition K c

/-- The normalized icon uses actual identity adjoint equivalences at the same mapped object. -/
def constantImageNormalizedEquivalence :
    Bicategory.Equivalence (constantImageSource (B := B) K c).onObjects
      (constantImageTarget K c).onObjects :=
  Pseudofunctor.StrongTrans.pointwiseEquivalence (constantImageIcon K c).normalizedStrong
    (fun _ => Bicategory.Equivalence.id (K.obj c)) (by intro a; rfl)

/-- The same complete constant image has its actual adjoint equivalence to the mapped-object
constant. -/
def constantImageEquivalence :
    Bicategory.Equivalence ((constant B c).comp K) (constant B (K.obj c)) :=
  Bicategory.Equivalence.rebase (constantImageSource K c).onObjects_eq.symm
    (constantImageTarget K c).onObjects_eq.symm (constantImageNormalizedEquivalence K c)

/-- Its whole forward strong transformation is the same proved original identity-comparison icon. -/
theorem constantImageEquivalence_hom_heq :
    HEq (constantImageEquivalence (B := B) K c).hom
      (constantImageIcon (B := B) K c).normalizedStrong :=
  Bicategory.Equivalence.rebase_hom _ _ (constantImageNormalizedEquivalence K c)

/-- Every supplied native two-cell retains the complete image-constant naturality equation. -/
theorem constantImageEquivalence_twoCell {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    ((constant B c).comp K).map₂ η ▷ (constantImageEquivalence K c).hom.app b ≫
      ((constantImageEquivalence K c).hom.naturality g).hom =
    ((constantImageEquivalence K c).hom.naturality f).hom ≫
      (constantImageEquivalence K c).hom.app a ◁ (constant B (K.obj c)).map₂ η :=
  (constantImageEquivalence K c).hom.naturality_naturality η

end CategoryTheory.Pseudofunctor
