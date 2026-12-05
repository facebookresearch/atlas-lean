/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalClosedPrefixCofanReadback

/-!
# Transport of the attachment legs on the retained cofan points

Identifying the two chosen cofans identifies their points. Transport by an
arrow isomorphism changes the two attaching legs by its corresponding
components, after using the exact point equalities of the retained cofans.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Limits

namespace HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments.SameCofans

universe u v w t

variable {C : Type u} [Category.{v} C] {I : Type t} {A B : I → C}
  {g : ∀ i, A i ⟶ B i}
  {P Q P' Q' : C} {f : P ⟶ Q} {f' : P' ⟶ Q'}
  {a : AttachCells.{w} g f} {b : AttachCells.{w} g f'}

private theorem point_eq (M : I → C) {U V : Type w} (p : U = V)
    {x : U → I} {y : V → I} (hLabels : HEq x y)
    (source : Cofan (fun j => M (x j))) (target : Cofan (fun j => M (y j)))
    (hCofan : HEq source target) : source.pt = target.pt := by
  subst V
  have labels : x = y := eq_of_heq hLabels
  subst y
  have same : source = target := eq_of_heq hCofan
  exact congrArg Cocone.pt same

/-- The equality of chosen source cofans identifies their actual points. -/
theorem sourcePoint (h : SameCofans a b) : a.cofan₁.pt = b.cofan₁.pt :=
  point_eq A h.1 h.2.1 a.cofan₁ b.cofan₁ h.2.2.1

/-- The equality of chosen target cofans identifies their actual points. -/
theorem targetPoint (h : SameCofans a b) : a.cofan₂.pt = b.cofan₂.pt :=
  point_eq B h.1 h.2.1 a.cofan₂ b.cofan₂ h.2.2.2.1

private theorem injection_with_casts (M : I → C) {U V : Type w} (p : U = V)
    {x : U → I} {y : V → I} (hLabels : HEq x y)
    (source : Cofan (fun j => M (x j))) (target : Cofan (fun j => M (y j)))
    (hCofan : HEq source target) (index : U) (hLabel : x index = y (cast p index)) :
    source.inj index ≫ eqToHom (point_eq M p hLabels source target hCofan) =
      eqToHom (congrArg M hLabel) ≫ target.inj (cast p index) := by
  subst V
  have labels : x = y := eq_of_heq hLabels
  subst y
  have same : source = target := eq_of_heq hCofan
  subst target
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The source injection commutes with the exact cofan-point and label transports. -/
theorem sourceInjection_cast (h : SameCofans a b) (index : a.ι) :
    a.cofan₁.inj index ≫ eqToHom (sourcePoint h) =
      eqToHom (congrArg A (h.label_eq index)) ≫ b.cofan₁.inj (h.indexEquiv index) :=
  injection_with_casts A h.1 h.2.1 a.cofan₁ b.cofan₁ h.2.2.1 index (h.label_eq index)

/-- The target injection commutes with the exact cofan-point and label transports. -/
theorem targetInjection_cast (h : SameCofans a b) (index : a.ι) :
    a.cofan₂.inj index ≫ eqToHom (targetPoint h) =
      eqToHom (congrArg B (h.label_eq index)) ≫ b.cofan₂.inj (h.indexEquiv index) :=
  injection_with_casts B h.1 h.2.1 a.cofan₂ b.cofan₂ h.2.2.2.1 index (h.label_eq index)

/-- Transport the source leg on the actual retained source cofan point. -/
theorem sourceLeg_ofArrowIso (a : AttachCells.{w} g f) (e : Arrow.mk f ≅ Arrow.mk f') :
    (a.ofArrowIso e).g₁ =
      eqToHom (sourcePoint (ofArrowIso_sameCofans a e)) ≫ a.g₁ ≫ e.hom.left :=
  (Category.id_comp _).symm

/-- Transport the target leg on the actual retained target cofan point. -/
theorem targetLeg_ofArrowIso (a : AttachCells.{w} g f) (e : Arrow.mk f ≅ Arrow.mk f') :
    (a.ofArrowIso e).g₂ =
      eqToHom (targetPoint (ofArrowIso_sameCofans a e)) ≫ a.g₂ ≫ e.hom.right :=
  (Category.id_comp _).symm

end HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments.SameCofans
