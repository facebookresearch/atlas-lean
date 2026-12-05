/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Sites.Elements.Topology

/-!
# Clients of the topology on a site of elements

The clients use an arbitrary site with independent object, morphism and value universes and an
arbitrary presheaf. They compute the topology for the coarsest and finest topologies, pull sieves
back along nonidentity arrows of elements, and restrict sheaves with values in an arbitrary
category along the projection and along `NatTrans.mapElements`.
-/

set_option autoImplicit false

open CategoryTheory Opposite Functor.Elements

universe w w' v u u₁ v₁

namespace ElementsTopologyTests

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {A : Cᵒᵖ ⥤ Type w}

-- The sieve comparison is an order isomorphism with inverse the pullback of sieves.
example (U : A.Elementsᵒᵖ) (S : Sieve U) :
    (Sieve.elementsEquiv U).symm (Sieve.elementsEquiv U S) = S :=
  (Sieve.elementsEquiv U).symm_apply_apply S

example (U : A.Elementsᵒᵖ) (R : Sieve U.unop.obj.unop) :
    Sieve.elementsEquiv U ((Sieve.elementsEquiv U).symm R) = R :=
  (Sieve.elementsEquiv U).apply_symm_apply R

example (U : A.Elementsᵒᵖ) (S S' : Sieve U) :
    Sieve.elementsEquiv U S ≤ Sieve.elementsEquiv U S' ↔ S ≤ S' :=
  (Sieve.elementsEquiv U).le_iff_le

example (U : A.Elementsᵒᵖ) (S : Sieve U) :
    Sieve.elementsEquiv U S = S.functorPushforward (π A).leftOp :=
  Sieve.elementsEquiv_apply S

-- Membership is tested on the canonical lift, and on the underlying arrow of any arrow.
example (U : A.Elementsᵒᵖ) (S : Sieve U) {Y : C} (f : Y ⟶ U.unop.obj.unop) :
    Sieve.elementsEquiv U S f ↔ S (liftOp U f) :=
  Sieve.elementsEquiv_iff S f

example {U V : A.Elementsᵒᵖ} (S : Sieve U) (g : V ⟶ U) :
    Sieve.elementsEquiv U S ((π A).leftOp.map g) ↔ S g :=
  Sieve.elementsEquiv_map_iff S g

example {U V : A.Elementsᵒᵖ} (R : Sieve U.unop.obj.unop) (g : V ⟶ U) :
    (Sieve.elementsEquiv U).symm R g ↔ R ((π A).leftOp.map g) :=
  Sieve.elementsEquiv_symm_iff R g

example (U : A.Elementsᵒᵖ) (S : Sieve U) {Y : C} {f : Y ⟶ U.unop.obj.unop}
    (hf : S.functorPushforward (π A).leftOp f) : S (liftOp U f) :=
  Sieve.mem_of_mem_functorPushforward_elements S hf

-- Every arrow factors through the lift of its underlying arrow by an identity-underlying iso.
example {U V : A.Elementsᵒᵖ} (g : V ⟶ U) :
    ((π A).leftOp.map (liftOp U ((π A).leftOp.map g))) = (π A).leftOp.map g := rfl

example {U V : A.Elementsᵒᵖ} (g : V ⟶ U) :
    (isoMk (x := A.elementsMk (op V.unop.obj.unop) (A.map g.unop.hom U.unop.val)) (y := V.unop)
        (Iso.refl _) (by simp)).op.hom ≫ liftOp U ((π A).leftOp.map g) = g :=
  isoMk_op_comp_liftOp g

example {U V : A.Elementsᵒᵖ} (g : V ⟶ U) :
    liftOp U ((π A).leftOp.map g) =
      (isoMk (x := A.elementsMk (op V.unop.obj.unop) (A.map g.unop.hom U.unop.val)) (y := V.unop)
        (Iso.refl _) (by simp)).op.inv ≫ g :=
  liftOp_eq_comp g

-- Pullback of sieves along a nonidentity arrow of elements.
example {U V : A.Elementsᵒᵖ} (g : V ⟶ U) (S : Sieve U) :
    Sieve.elementsEquiv V (S.pullback g) =
      (Sieve.elementsEquiv U S).pullback ((π A).leftOp.map g) :=
  Sieve.elementsEquiv_pullback g S

example {U V : A.Elementsᵒᵖ} (g : V ⟶ U) {S : Sieve U} (hS : S ∈ J.elements A U) :
    S.pullback g ∈ J.elements A V :=
  (J.elements A).pullback_stable g hS

-- Covering sieves correspond to covering sieves of `C`.
example {U : A.Elementsᵒᵖ} (S : Sieve U) :
    S ∈ J.elements A U ↔ Sieve.elementsEquiv U S ∈ J U.unop.obj.unop :=
  J.mem_elements_iff S

example (U : A.Elementsᵒᵖ) {R : Sieve U.unop.obj.unop} (hR : R ∈ J U.unop.obj.unop) :
    R.functorPullback (π A).leftOp ∈ J.elements A U :=
  J.elementsEquiv_symm_mem_elements U hR

-- The coarsest and the finest topologies give the coarsest and the finest topologies.
example : (⊥ : GrothendieckTopology C).elements A = ⊥ := by
  ext U S
  rw [GrothendieckTopology.mem_elements_iff, GrothendieckTopology.bot_covering,
    GrothendieckTopology.bot_covering, ← OrderIso.map_top (Sieve.elementsEquiv U),
    (Sieve.elementsEquiv U).injective.eq_iff]

example : (⊤ : GrothendieckTopology C).elements A = ⊤ := by
  ext U S
  simp only [GrothendieckTopology.mem_elements_iff, GrothendieckTopology.top_covering]

-- The empty sieve covers for the element topology exactly when it covers in `C`.
example (U : A.Elementsᵒᵖ) :
    (⊥ : Sieve U) ∈ J.elements A U ↔ (⊥ : Sieve U.unop.obj.unop) ∈ J U.unop.obj.unop := by
  rw [GrothendieckTopology.mem_elements_iff, OrderIso.map_bot]

-- The projection preserves and lifts covers.
example {U : A.Elementsᵒᵖ} {S : Sieve U} (hS : S ∈ J.elements A U) :
    S.functorPushforward (π A).leftOp ∈ J U.unop.obj.unop :=
  (J.elements_π_coverPreserving A).cover_preserve hS

example {U : A.Elementsᵒᵖ} {R : Sieve ((π A).leftOp.obj U)} (hR : R ∈ J _) :
    R.functorPullback (π A).leftOp ∈ J.elements A U :=
  (π A).leftOp.cover_lift (J.elements A) J hR

-- Restriction along the projection, for sheaves with values in any category.
example (V : Type u₁) [Category.{v₁} V] (F : Sheaf J V) : Sheaf (J.elements A) V :=
  ((π A).leftOp.sheafPushforwardContinuous V (J.elements A) J).obj F

example (F : Sheaf J (Type w')) (U : A.Elementsᵒᵖ) :
    (((π A).leftOp.sheafPushforwardContinuous (Type w') (J.elements A) J).obj F).obj.obj (op U) =
      F.obj.obj U.unop.obj :=
  rfl

example : Functor.IsContinuous (π A).leftOp (J.elements A) J :=
  Functor.isContinuous_of_coverPreserving (J.elements_π_compatiblePreserving A)
    (J.elements_π_coverPreserving A)

section MapElements

variable {B : Cᵒᵖ ⥤ Type w} (p : B ⟶ A)

-- Reindexing along `NatTrans.mapElements p`, with values in any category.
example (V : Type u₁) [Category.{v₁} V] (F : Sheaf (J.elements A) V) :
    Sheaf (J.elements B) V :=
  ((NatTrans.mapElements p).op.sheafPushforwardContinuous V (J.elements B) (J.elements A)).obj F

example (F : Sheaf (J.elements A) (Type w')) (U : B.Elementsᵒᵖ) :
    (((NatTrans.mapElements p).op.sheafPushforwardContinuous (Type w') (J.elements B)
      (J.elements A)).obj F).obj.obj (op U) =
      F.obj.obj (op (op (A.elementsMk U.unop.obj (p.app U.unop.obj U.unop.val)))) :=
  rfl

example {U : B.Elementsᵒᵖ} {S : Sieve U} (hS : S ∈ J.elements B U) :
    S.functorPushforward (NatTrans.mapElements p).op ∈ J.elements A _ :=
  (J.elements_mapElements_coverPreserving p).cover_preserve hS

example {U : B.Elementsᵒᵖ} {S : Sieve ((NatTrans.mapElements p).op.obj U)}
    (hS : S ∈ J.elements A _) :
    S.functorPullback (NatTrans.mapElements p).op ∈ J.elements B U :=
  (NatTrans.mapElements p).op.cover_lift (J.elements B) (J.elements A) hS

example : Functor.IsContinuous (NatTrans.mapElements p).op (J.elements B) (J.elements A) :=
  Functor.isContinuous_of_coverPreserving
    (J.elements_mapElements_compatiblePreserving p)
    (J.elements_mapElements_coverPreserving p)

-- The projection of `B` factors through `NatTrans.mapElements p` and the projection of `A`.
example : (NatTrans.mapElements p).op ⋙ (π A).leftOp = (π B).leftOp := rfl

end MapElements

end ElementsTopologyTests
