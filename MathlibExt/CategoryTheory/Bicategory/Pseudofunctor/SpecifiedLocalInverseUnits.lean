/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseForwardUnits
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseUnitReadback
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseNaturality

@[expose] public section

/-!
# Derived native unit laws of the specified inverse pseudofunctor

Both inverse unit laws are reflected through the SAME actual local
Hom equivalences. Original forward unit/compositor maps and actual
local counits supply their complete source pasting equations.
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
/-- The SAME specified inverse unitor/compositor satisfy the complete original left-unit law. -/
theorem left_unit {a b : C} (f : a ⟶ b) :
    D.prelax.map₂ (λ_ f).hom = (D.mapComp (𝟙 a) f).hom ≫
      (D.mapId a).hom ▷ D.prelax.map f ≫ (λ_ (D.prelax.map f)).hom := by
  apply (D.forwardEquivalence a b).functor.map_injective
  rw [(D.forwardEquivalence a b).functor.map_comp, (D.forwardEquivalence a b).functor.map_comp]
  rw [D.mapComp_hom_image]
  let Q := D.forward a b
  let G := D.prelax
  have hCounit := D.mapIso_naturality (λ_ f).hom
  have hF := D.forward_left_unit (G.map f)
  have hComp := D.forwardComp_naturality_left (D.mapId a).hom (G.map f)
  have hUnit := D.mapId_counit a
  have hM := D.mapComp_counit (𝟙 a) f
  rw [D.mapComp_hom_forward] at hM
  change Q.map (G.map₂ (λ_ f).hom) = (D.mapCompImage (𝟙 a) f).hom ≫
    Q.map ((D.mapId a).hom ▷ G.map f) ≫ Q.map (λ_ (G.map f)).hom
  apply (cancel_mono (D.mapIso f).hom).1
  rw [hCounit]
  let κ := D.mapIso f
  let P := D.forwardComp (G.map (𝟙 a)) (G.map f)
  let P' := D.forwardComp (𝟙 (D.obj a)) (G.map f)
  let I := D.forwardId a
  have hFκ := congrArg (fun t => t ≫ κ.hom) hF
  have hFMap : Q.map (λ_ (G.map f)).hom ≫ κ.hom =
      P'.hom ≫ I.hom ▷ (D.forward a b).obj (G.map f) ≫
        (λ_ ((D.forward a b).obj (G.map f))).hom ≫ κ.hom := by
    simpa only [Category.assoc] using hFκ
  simp only [Category.assoc]
  rw [hFMap]
  have hCompTail := congrArg (fun t => t ≫ I.hom ▷ (D.forward a b).obj (G.map f) ≫
    (λ_ ((D.forward a b).obj (G.map f))).hom ≫ κ.hom) hComp
  have hCompWhole := congrArg (fun t => (D.mapCompImage (𝟙 a) f).hom ≫ t) hCompTail
  simp only [Category.assoc] at hCompWhole
  rw [hCompWhole]
  have hUnitWhisker :
      ((D.forward a a).map (D.mapId a).hom ▷ (D.forward a b).obj (G.map f)) ≫
        (I.hom ▷ (D.forward a b).obj (G.map f)) =
      (D.mapIso (𝟙 a)).hom ▷ (D.forward a b).obj (G.map f) := by
    rw [← Bicategory.comp_whiskerRight, hUnit]
  have hUnitWhole := congrArg (fun t => (D.mapCompImage (𝟙 a) f).hom ≫ P.hom ≫ t ≫
    (λ_ ((D.forward a b).obj (G.map f))).hom ≫ κ.hom) hUnitWhisker
  simp only [Category.assoc] at hUnitWhole
  rw [hUnitWhole]
  have hLeftUnit := (Bicategory.leftUnitor_naturality κ.hom).symm
  have hLeftUnitWhole := congrArg (fun t => (D.mapCompImage (𝟙 a) f).hom ≫ P.hom ≫
    (D.mapIso (𝟙 a)).hom ▷ (D.forward a b).obj (G.map f) ≫ t) hLeftUnit
  rw [hLeftUnitWhole]
  have hFinal := congrArg (fun t => t ≫ (λ_ f).hom) hM
  simpa only [Category.assoc] using hFinal.symm

set_option backward.isDefEq.respectTransparency false in
/-- The same actual inverse unitor/compositor retain the complete opposite right-unit law. -/
theorem right_unit {a b : C} (f : a ⟶ b) :
    D.prelax.map₂ (ρ_ f).hom = (D.mapComp f (𝟙 b)).hom ≫
      D.prelax.map f ◁ (D.mapId b).hom ≫ (ρ_ (D.prelax.map f)).hom := by
  apply (D.forwardEquivalence a b).functor.map_injective
  rw [(D.forwardEquivalence a b).functor.map_comp, (D.forwardEquivalence a b).functor.map_comp]
  rw [D.mapComp_hom_image]
  let Q := D.forward a b
  let G := D.prelax
  have hCounit := D.mapIso_naturality (ρ_ f).hom
  have hF := D.forward_right_unit (G.map f)
  have hComp := D.forwardComp_naturality_right (G.map f) (D.mapId b).hom
  have hUnit := D.mapId_counit b
  have hM := D.mapComp_counit f (𝟙 b)
  rw [D.mapComp_hom_forward] at hM
  change Q.map (G.map₂ (ρ_ f).hom) = (D.mapCompImage f (𝟙 b)).hom ≫
    Q.map (G.map f ◁ (D.mapId b).hom) ≫ Q.map (ρ_ (G.map f)).hom
  apply (cancel_mono (D.mapIso f).hom).1
  rw [hCounit]
  let κ := D.mapIso f
  let P := D.forwardComp (G.map f) (G.map (𝟙 b))
  let P' := D.forwardComp (G.map f) (𝟙 (D.obj b))
  let I := D.forwardId b
  have hFκ := congrArg (fun t => t ≫ κ.hom) hF
  have hFMap : Q.map (ρ_ (G.map f)).hom ≫ κ.hom =
      P'.hom ≫ (D.forward a b).obj (G.map f) ◁ I.hom ≫
        (ρ_ ((D.forward a b).obj (G.map f))).hom ≫ κ.hom := by
    simpa only [Category.assoc] using hFκ
  simp only [Category.assoc]
  rw [hFMap]
  have hCompTail := congrArg (fun t => t ≫ (D.forward a b).obj (G.map f) ◁ I.hom ≫
    (ρ_ ((D.forward a b).obj (G.map f))).hom ≫ κ.hom) hComp
  have hCompWhole := congrArg (fun t => (D.mapCompImage f (𝟙 b)).hom ≫ t) hCompTail
  simp only [Category.assoc] at hCompWhole
  rw [hCompWhole]
  have hUnitWhisker :
      (D.forward a b).obj (G.map f) ◁ (D.forward b b).map (D.mapId b).hom ≫
        (D.forward a b).obj (G.map f) ◁ I.hom =
      (D.forward a b).obj (G.map f) ◁ (D.mapIso (𝟙 b)).hom := by
    rw [← Bicategory.whiskerLeft_comp, hUnit]
  have hUnitWhole := congrArg (fun t => (D.mapCompImage f (𝟙 b)).hom ≫ P.hom ≫ t ≫
    (ρ_ ((D.forward a b).obj (G.map f))).hom ≫ κ.hom) hUnitWhisker
  simp only [Category.assoc] at hUnitWhole
  rw [hUnitWhole]
  have hRightUnit := (Bicategory.rightUnitor_naturality κ.hom).symm
  have hRightUnitWhole := congrArg (fun t => (D.mapCompImage f (𝟙 b)).hom ≫ P.hom ≫
    (D.forward a b).obj (G.map f) ◁ (D.mapIso (𝟙 b)).hom ≫ t) hRightUnit
  rw [hRightUnitWhole]
  have hExchange := Bicategory.whisker_exchange κ.hom (D.mapIso (𝟙 b)).hom
  have hExchangeWhole := congrArg (fun t => (D.mapCompImage f (𝟙 b)).hom ≫ P.hom ≫ t ≫ (ρ_ f).hom) hExchange
  simp only [Category.assoc] at hExchangeWhole
  rw [hExchangeWhole]
  have hFinal := congrArg (fun t => t ≫ (ρ_ f).hom) hM
  simpa only [Category.assoc] using hFinal.symm

end CategoryTheory.Pseudofunctor.SpecifiedLocalInverse
