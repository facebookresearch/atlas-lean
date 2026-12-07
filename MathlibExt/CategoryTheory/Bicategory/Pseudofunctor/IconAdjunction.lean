/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Icon
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations
import MathlibExt.CategoryTheory.Bicategory.Adjunction.RightTransport

/-!
# Original adjunction data under an invertible icon

Identity-component Hom comparisons preserve the image unit and counit after
transporting their actual one-morphisms. No adjunction-choice certificate is
used: the equations follow from the icon's original Hom naturality and its
unit/compositor squares.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u₁ u₂ v₁ v₂ w₁ w₂
open CategoryTheory CategoryTheory.Bicategory
namespace CategoryTheory.Pseudofunctor
variable {B : Type u₁} [Bicategory.{w₁,v₁} B] {C : Type u₂} [Bicategory.{w₂,v₂} C]

/-- The image of the specified original adjunction unit at the fixed object function. -/
def WithObjects.mapUnit {o : B → C} (F : WithObjects o) {a b : B}
    (f : a ⟶ b) (g : b ⟶ a) (η : 𝟙 a ⟶ f ≫ g) :
    𝟙 (o a) ⟶ (F.homFunctor a b).obj f ≫ (F.homFunctor b a).obj g :=
  (F.unit a).inv ≫ (F.homFunctor a a).map η ≫ (F.compositor f g).hom

/-- The image of the specified original adjunction counit at those same fixed objects. -/
def WithObjects.mapCounit {o : B → C} (F : WithObjects o) {a b : B}
    (f : a ⟶ b) (g : b ⟶ a) (ε : g ≫ f ⟶ 𝟙 b) :
    (F.homFunctor b a).obj g ≫ (F.homFunctor a b).obj f ⟶ 𝟙 (o b) :=
  (F.compositor g f).inv ≫ (F.homFunctor b b).map ε ≫ (F.unit b).hom

/-- The actual image adjunction at the fixed original object function. -/
def WithObjects.mapAdjunction {o : B → C} (F : WithObjects o) {a b : B}
    {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    Bicategory.Adjunction ((F.homFunctor a b).obj f) ((F.homFunctor b a).obj g) := by
  rcases F with ⟨F,hF⟩
  cases hF
  exact F.mapAdjunction adj

/-- The actual image adjunction keeps the prescribed original unit map. -/
theorem WithObjects.mapAdjunction_unit {o : B → C} (F : WithObjects o) {a b : B}
    {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    (F.mapAdjunction adj).unit = F.mapUnit f g adj.unit := by
  rcases F with ⟨F,hF⟩
  cases hF
  rfl

/-- The actual image adjunction keeps the prescribed original counit map. -/
theorem WithObjects.mapAdjunction_counit {o : B → C} (F : WithObjects o) {a b : B}
    {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    (F.mapAdjunction adj).counit = F.mapCounit f g adj.counit := by
  rcases F with ⟨F,hF⟩
  cases hF
  rfl

namespace Icon
variable {o : B → C} {F G : WithObjects o} (α : Icon F G)

/-- The transported image unit retains the two actual original Hom comparison components. -/
theorem mapUnit_naturality {a b : B} (f : a ⟶ b) (g : b ⟶ a) (η : 𝟙 a ⟶ f ≫ g) :
    F.mapUnit f g η ≫ (α.homIso a b).hom.app f ▷ (F.homFunctor b a).obj g ≫
      (G.homFunctor a b).obj f ◁ (α.homIso b a).hom.app g = G.mapUnit f g η := by
  have hu : (F.unit a).inv ≫ (α.homIso a a).hom.app (𝟙 a) = (G.unit a).inv := by
    apply (cancel_mono (G.unit a).hom).mp
    rw [Category.assoc, α.unit, Iso.inv_hom_id, Iso.inv_hom_id]
  have hn := (α.homIso a a).hom.naturality η
  unfold WithObjects.mapUnit
  have hc := congrArg (fun q => (F.unit a).inv ≫ (F.homFunctor a a).map η ≫ q)
    (α.composition f g).symm
  have hn' := congrArg (fun q => (F.unit a).inv ≫ q ≫ (G.compositor f g).hom) hn
  have hu' := congrArg (fun q => q ≫ (G.homFunctor a a).map η ≫ (G.compositor f g).hom) hu
  calc
    _ = (F.unit a).inv ≫ (F.homFunctor a a).map η ≫
        (α.homIso a a).hom.app (f ≫ g) ≫ (G.compositor f g).hom := by
      simpa only [Category.assoc] using hc
    _ = (F.unit a).inv ≫ (α.homIso a a).hom.app (𝟙 a) ≫
        (G.homFunctor a a).map η ≫ (G.compositor f g).hom := by
      simpa only [Category.assoc] using hn'
    _ = _ := by simpa only [Category.assoc] using hu'


/-- The transported image counit keeps the same specified original comparison components. -/
theorem mapCounit_naturality {a b : B} (f : a ⟶ b) (g : b ⟶ a) (ε : g ≫ f ⟶ 𝟙 b) :
    (α.homIso b a).hom.app g ▷ (F.homFunctor a b).obj f ≫
      (G.homFunctor b a).obj g ◁ (α.homIso a b).hom.app f ≫ G.mapCounit f g ε =
        F.mapCounit f g ε := by
  have hc : (F.compositor g f).hom ≫
      ((α.homIso b a).hom.app g ▷ (F.homFunctor a b).obj f ≫
        (G.homFunctor b a).obj g ◁ (α.homIso a b).hom.app f) =
      (α.homIso b b).hom.app (g ≫ f) ≫ (G.compositor g f).hom := by
    exact (α.composition g f).symm
  have hn := (α.homIso b b).hom.naturality ε
  unfold WithObjects.mapCounit
  apply (cancel_epi (F.compositor g f).hom).mp
  have hc' := congrArg (fun q => q ≫ (G.compositor g f).inv ≫
    (G.homFunctor b b).map ε ≫ (G.unit b).hom) hc
  have hn' := congrArg (fun q => q ≫ (G.unit b).hom) hn.symm
  have hu' := congrArg (fun q => (F.homFunctor b b).map ε ≫ q) (α.unit b)
  calc
    _ = (α.homIso b b).hom.app (g ≫ f) ≫ (G.homFunctor b b).map ε ≫ (G.unit b).hom := by
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hc'
    _ = (F.homFunctor b b).map ε ≫ (α.homIso b b).hom.app (𝟙 b) ≫ (G.unit b).hom := by
      simpa only [Category.assoc] using hn'
    _ = (F.homFunctor b b).map ε ≫ (F.unit b).hom := by
      simpa only [Category.assoc] using hu'
    _ = _ := by simp only [Iso.hom_inv_id_assoc]


/-- Transporting the specified image adjunction along the actual icon recovers the other image adjunction. -/
theorem mapAdjunction_naturality {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) :
    ((F.mapAdjunction adj).ofIsoLeft ((α.homIso a b).app f)).ofIsoRight
      ((α.homIso b a).app g).symm = G.mapAdjunction adj := by
  apply Bicategory.Adjunction.ext
  · simp only [Bicategory.Adjunction.ofIsoLeft_unit, Bicategory.Adjunction.ofIsoRight_unit,
      Iso.app_hom, Iso.symm_inv, WithObjects.mapAdjunction_unit]
    simpa only [Category.assoc] using α.mapUnit_naturality f g adj.unit
  · simp only [Bicategory.Adjunction.ofIsoLeft_counit, Bicategory.Adjunction.ofIsoRight_counit,
      Iso.app_inv, Iso.symm_hom, WithObjects.mapAdjunction_counit]
    have h := α.symm.mapCounit_naturality f g adj.counit
    simpa only [Icon.symm, Iso.symm_hom, Category.assoc] using h

end Icon
end CategoryTheory.Pseudofunctor
