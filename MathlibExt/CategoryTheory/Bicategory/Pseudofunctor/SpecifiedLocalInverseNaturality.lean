/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseImageNaturality
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseForwardNaturality

@[expose] public section

/-!
# Derived naturality of specified inverse compositors

The actual local Hom equivalence reflects the complete image square.
The square itself is derived from local-counit naturality and the
original forward pseudofunctor compositor, preserving arbitrary
noninvertible target two-morphisms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uB vB wB uC vC wC

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Pseudofunctor.SpecifiedLocalInverse

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F : B ⥤ᵖ C} (D : F.SpecifiedLocalInverse)

set_option backward.isDefEq.respectTransparency false in
/-- The specified native inverse's compositor is natural in its original left factor. -/
theorem mapComp_naturality_left {a b c : C} {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) :
    D.prelax.map₂ (α ▷ g) ≫ (D.mapComp f' g).hom =
      (D.mapComp f g).hom ≫ D.prelax.map₂ α ▷ D.prelax.map g := by
  apply (D.forwardEquivalence a c).functor.map_injective
  rw [(D.forwardEquivalence a c).functor.map_comp, (D.forwardEquivalence a c).functor.map_comp,
    D.mapComp_hom_image, D.mapComp_hom_image]
  let Q := D.forward a c
  let G := D.prelax
  let κf := D.mapIso f
  let κf' := D.mapIso f'
  let κg := D.mapIso g
  let Pf := D.forwardComp (G.map f) (G.map g)
  let Pf' := D.forwardComp (G.map f') (G.map g)
  have hNat := D.mapIso_naturality α
  have hComp := D.forwardComp_naturality_left (G.map₂ α) (G.map g)
  have hOuter := D.mapIso_naturality (α ▷ g)
  have hM := D.mapComp_counit f g
  have hM' := D.mapComp_counit f' g
  rw [D.mapComp_hom_forward] at hM hM'
  change Q.map (G.map₂ (α ▷ g)) ≫ (D.mapCompImage f' g).hom =
    (D.mapCompImage f g).hom ≫ Q.map (G.map₂ α ▷ G.map g)
  let suffix := Pf'.hom ≫ κf'.hom ▷ (D.forward b c).obj (G.map g) ≫ f' ◁ κg.hom
  apply (cancel_mono suffix).1
  dsimp only [suffix]
  rw [Category.assoc, hM']
  rw [hOuter]
  simp only [Category.assoc]
  have hCompTail := congrArg (fun t => t ≫ κf'.hom ▷ (D.forward b c).obj (G.map g) ≫ f' ◁ κg.hom) hComp
  have hCompWhole := congrArg (fun t => (D.mapCompImage f g).hom ≫ t) hCompTail
  simp only [Category.assoc] at hCompWhole
  rw [hCompWhole]
  have hWhisker :
      ((D.forward a b).map (G.map₂ α) ▷ (D.forward b c).obj (G.map g)) ≫
        (κf'.hom ▷ (D.forward b c).obj (G.map g)) =
      (κf.hom ▷ (D.forward b c).obj (G.map g)) ≫ (α ▷ (D.forward b c).obj (G.map g)) := by
    rw [← Bicategory.comp_whiskerRight, hNat, Bicategory.comp_whiskerRight]
  have hWhiskerTail := congrArg (fun t => t ≫ f' ◁ κg.hom) hWhisker
  have hWhiskerWhole := congrArg (fun t => (D.mapCompImage f g).hom ≫ Pf.hom ≫ t) hWhiskerTail
  simp only [Category.assoc] at hWhiskerWhole
  rw [hWhiskerWhole]
  have hExchange := (Bicategory.whisker_exchange α κg.hom).symm
  have hExchangeWhole := congrArg
    (fun t => (D.mapCompImage f g).hom ≫ Pf.hom ≫ κf.hom ▷ (D.forward b c).obj (G.map g) ≫ t) hExchange
  rw [hExchangeWhole]
  have hFinal := congrArg (fun t => t ≫ α ▷ g) hM
  simpa only [Category.assoc] using hFinal.symm

set_option backward.isDefEq.respectTransparency false in
/-- The SAME specified inverse compositor is natural in its actual original right factor. -/
theorem mapComp_naturality_right {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} (α : g ⟶ g') :
    D.prelax.map₂ (f ◁ α) ≫ (D.mapComp f g').hom =
      (D.mapComp f g).hom ≫ D.prelax.map f ◁ D.prelax.map₂ α := by
  apply (D.forwardEquivalence a c).functor.map_injective
  rw [(D.forwardEquivalence a c).functor.map_comp, (D.forwardEquivalence a c).functor.map_comp,
    D.mapComp_hom_image, D.mapComp_hom_image]
  let Q := D.forward a c
  let G := D.prelax
  let κf := D.mapIso f
  let κg := D.mapIso g
  let κg' := D.mapIso g'
  let Pf := D.forwardComp (G.map f) (G.map g)
  let Pf' := D.forwardComp (G.map f) (G.map g')
  have hNat := D.mapIso_naturality α
  have hComp := D.forwardComp_naturality_right (G.map f) (G.map₂ α)
  have hOuter := D.mapIso_naturality (f ◁ α)
  have hM := D.mapComp_counit f g
  have hM' := D.mapComp_counit f g'
  rw [D.mapComp_hom_forward] at hM hM'
  change Q.map (G.map₂ (f ◁ α)) ≫ (D.mapCompImage f g').hom =
    (D.mapCompImage f g).hom ≫ Q.map (G.map f ◁ G.map₂ α)
  let suffix := Pf'.hom ≫ κf.hom ▷ (D.forward b c).obj (G.map g') ≫ f ◁ κg'.hom
  apply (cancel_mono suffix).1
  dsimp only [suffix]
  rw [Category.assoc, hM', hOuter]
  simp only [Category.assoc]
  have hCompTail := congrArg (fun t => t ≫ κf.hom ▷ (D.forward b c).obj (G.map g') ≫ f ◁ κg'.hom) hComp
  have hCompWhole := congrArg (fun t => (D.mapCompImage f g).hom ≫ t) hCompTail
  simp only [Category.assoc] at hCompWhole
  rw [hCompWhole]
  have hExchange := Bicategory.whisker_exchange κf.hom ((D.forward b c).map (G.map₂ α))
  have hExchangeWhole := congrArg (fun t => (D.mapCompImage f g).hom ≫ Pf.hom ≫ t ≫ f ◁ κg'.hom) hExchange
  simp only [Category.assoc] at hExchangeWhole
  rw [hExchangeWhole]
  have hWhisker :
      f ◁ (D.forward b c).map (G.map₂ α) ≫ f ◁ κg'.hom = f ◁ κg.hom ≫ f ◁ α := by
    rw [← Bicategory.whiskerLeft_comp, hNat, Bicategory.whiskerLeft_comp]
  have hWhiskerWhole := congrArg (fun t => (D.mapCompImage f g).hom ≫ Pf.hom ≫
    κf.hom ▷ (D.forward b c).obj (G.map g) ≫ t) hWhisker
  rw [hWhiskerWhole]
  have hFinal := congrArg (fun t => t ≫ f ◁ α) hM
  simpa only [Category.assoc] using hFinal.symm

end CategoryTheory.Pseudofunctor.SpecifiedLocalInverse
