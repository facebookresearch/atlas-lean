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

import MathlibExt.CategoryTheory.Tricategory.Gray.ToTricategory

/-!
# Gray tricategory structure, data, and cells clients

Minimal generic clients for `GrayCategory.toTricategoryStruct`,
`GrayCategory.toTricategoryData`, and `GrayCategory.toTricategoryCells`: exact
bundle types, diagrammatic composition and compositor projections, the reused
hom bicategory, and component-level associator/unitor and modification
orientations. The naturality clients pin all four modification equations, and
the final clients pin all three tricategory axioms. No bundled `Gray`,
tensor/unit/internal-hom, Yoneda, or strictification claims.
-/

namespace CategoryTheory.GrayTricategoryTests

noncomputable section

open CategoryTheory Bicategory GrayCategoryStruct GrayCategoryOps
open TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

attribute [local instance] GrayCategoryStruct.homBicategory
attribute [local instance] GrayCategoryStruct.homStrict

universe x w v u

variable (B : Type u) [GrayCategory.{x, w, v} B]
variable {a b c d : B}

example : TricategoryStruct.{x, w, v, u} B :=
  GrayCategory.toTricategoryStruct B

example (d : B) : (GrayCategory.toTricategoryStruct B).id' d = 𝟙 d :=
  GrayCategory.toTricategoryStruct_id d

example (p : (a ⟶ b) × (b ⟶ c)) :
    (GrayCategory.toTricategoryStruct B).comp'.obj p = p.1 ≫ p.2 :=
  GrayCategory.toTricategoryStruct_comp_obj p

/-- Composition-map orientation over distinct endpoints: a swapped whiskering
order would break this projection. -/
example {p q : (a ⟶ b) × (b ⟶ c)} (u : p ⟶ q) :
    (GrayCategory.toTricategoryStruct B).comp'.map u =
      (u.1 ▷ₖ p.2) ≫ (q.1 ◁ₖ u.2) :=
  GrayCategory.toTricategoryStruct_comp_map u

/-- The 3-cell map changes the first component before the second. -/
example {p q : (a ⟶ b) × (b ⟶ c)} {u v : p ⟶ q} (Γ : u ⟶ v) :
    (GrayCategory.toTricategoryStruct B).comp'.map₂ Γ =
      ((Γ.1 ▷₃ₖ p.2) ▷ (q.1 ◁ₖ u.2)) ≫
        ((v.1 ▷ₖ p.2) ◁ (q.1 ◁₃ₖ Γ.2)) :=
  GrayCategory.toTricategoryStruct_comp_map₂ Γ

example (p : (a ⟶ b) × (b ⟶ c)) :
    (GrayCategory.toTricategoryStruct B).comp'.mapId p =
      eqToIso (show (𝟙 p.1 ▷ₖ p.2) ≫ (p.1 ◁ₖ 𝟙 p.2) = 𝟙 (p.1 ≫ p.2) by
        simp [whiskerR_id₂, whiskerL_id₂]) :=
  GrayCategory.toTricategoryStruct_comp_mapId p

/-- The compositor crosses exactly `v.1` and `u.2` using the Gray tensorator. -/
example {p q r : (a ⟶ b) × (b ⟶ c)} (u : p ⟶ q) (v : q ⟶ r) :
    (GrayCategory.toTricategoryStruct B).comp'.mapComp u v =
      eqToIso (show ((u.1 ≫ v.1) ▷ₖ p.2) ≫ (r.1 ◁ₖ (u.2 ≫ v.2)) =
        ((u.1 ▷ₖ p.2) ≫ (v.1 ▷ₖ p.2)) ≫
          ((r.1 ◁ₖ u.2) ≫ (r.1 ◁ₖ v.2)) by
        rw [whiskerR_comp₂, whiskerL_comp₂]) ≪≫
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso _ (whiskerRightIso (GrayCategory.tensorator v.1 u.2) _) ≪≫
      (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) :=
  GrayCategory.toTricategoryStruct_comp_mapComp u v

example (d e : B) : Bicategory.{x, w} (d ⟶ e) := by
  letI := GrayCategory.toTricategoryStruct B
  infer_instance

-- `toTricategoryData` bundle and component orientations via public projections.
example : TricategoryData.{x, w, v, u} B := by
  letI := GrayCategory.toTricategoryStruct B
  exact GrayCategory.toTricategoryData B

example : (GrayCategory.toTricategoryData B).toTricategoryStruct =
    GrayCategory.toTricategoryStruct B :=
  GrayCategory.toTricategoryData_toTricategoryStruct

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    letI := GrayCategory.toTricategoryData B
    assoc₂ f g h = eqToHom (Category.assoc f g h) :=
  GrayCategory.toTricategoryData_assoc₂ f g h

/-- Associator naturality is equality transport, even when all three endpoints change. -/
example {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    letI := GrayCategory.toTricategoryData B
    ∃ p : ((u₁ ⊗ₜ u₂) ⊗ₜ u₃) ≫ α_ₜ f' g' h' =
        α_ₜ f g h ≫ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)),
      (TricategoryData.assocNat u₁ u₂ u₃).hom = eqToHom p := by
  let := GrayCategory.toTricategoryData B
  exact ⟨_, GrayCategory.toTricategoryData_assocNat_hom u₁ u₂ u₃⟩

example (f : a ⟶ b) :
    letI := GrayCategory.toTricategoryData B
    lUnit₂ f = eqToHom (Category.id_comp f) :=
  GrayCategory.toTricategoryData_lUnit₂ f

example (g : b ⟶ c) :
    letI := GrayCategory.toTricategoryData B
    rUnit₂Inv g = eqToHom (Category.comp_id g).symm :=
  GrayCategory.toTricategoryData_rUnit₂Inv g

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((f ≫ g) ≫ h ⟶ f ≫ (g ≫ h)) := by
  letI := GrayCategory.toTricategoryData B
  exact TricategoryData.assoc₂ f g h

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (f ≫ (g ≫ h) ⟶ (f ≫ g) ≫ h) := by
  letI := GrayCategory.toTricategoryData B
  exact (TricategoryData.associator (a := a) (b := b) (c := c) (d := d)).inv.app
    (f, g, h)

example (f : a ⟶ b) : (𝟙 a ≫ f ⟶ f) := by
  letI := GrayCategory.toTricategoryData B
  exact TricategoryData.lUnit₂ f

example (f : a ⟶ b) : (f ⟶ 𝟙 a ≫ f) := by
  letI := GrayCategory.toTricategoryData B
  exact TricategoryData.lUnit₂Inv f

example (g : b ⟶ c) : (g ≫ 𝟙 c ⟶ g) := by
  letI := GrayCategory.toTricategoryData B
  exact TricategoryData.rUnit₂ g

example (g : b ⟶ c) : (g ⟶ g ≫ 𝟙 c) := by
  letI := GrayCategory.toTricategoryData B
  exact TricategoryData.rUnit₂Inv g

example : TricategoryCells.{x, w, v, u} B :=
  GrayCategory.toTricategoryCells B

example : (GrayCategory.toTricategoryCells B).toTricategoryData =
    GrayCategory.toTricategoryData B :=
  GrayCategory.toTricategoryCells_toTricategoryData

example {e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    letI := GrayCategory.toTricategoryCells B
    pentSrc f g h i ≅ pentTgt f g h i :=
  (GrayCategory.toTricategoryCells B).pentagonator f g h i

example (f : a ⟶ b) (g : b ⟶ c) :
    letI := GrayCategory.toTricategoryCells B
    unitSrc f g ≅ 𝟙 (f ≫ g) :=
  (GrayCategory.toTricategoryCells B).unitor f g

example (f : a ⟶ b) (g : b ⟶ c) :
    letI := GrayCategory.toTricategoryCells B
    lUnitSrc f g ≅ lUnitTgt f g :=
  (GrayCategory.toTricategoryCells B).leftUnitorComp f g

example (f : a ⟶ b) (g : b ⟶ c) :
    letI := GrayCategory.toTricategoryCells B
    rUnitSrc f g ≅ rUnitTgt f g :=
  (GrayCategory.toTricategoryCells B).rightUnitorComp f g

example {e : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    {i i' : d ⟶ e} (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    letI := GrayCategory.toTricategoryCells B
    (((u₁ ⊗ₜ u₂) ⊗ₜ u₃) ⊗ₜ u₄) ◁
          (TricategoryCells.pentagonator f' g' h' i').hom ≫
        pentTgtNat u₁ u₂ u₃ u₄ =
      pentSrcNat u₁ u₂ u₃ u₄ ≫
        (TricategoryCells.pentagonator f g h i).hom ▷
          (u₁ ⊗ₜ (u₂ ⊗ₜ (u₃ ⊗ₜ u₄))) := by
  let := GrayCategory.toTricategoryCells B
  exact TricategoryCells.pentagonator_naturality u₁ u₂ u₃ u₄

example {f f' : a ⟶ b} {g g' : b ⟶ c} (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    letI := GrayCategory.toTricategoryCells B
    (u₁ ⊗ₜ u₂) ◁ (TricategoryCells.unitor f' g').hom ≫ unitTgtNat u₁ u₂ =
      unitSrcNat u₁ u₂ ≫
        (TricategoryCells.unitor f g).hom ▷ (u₁ ⊗ₜ u₂) := by
  let := GrayCategory.toTricategoryCells B
  exact TricategoryCells.unitor_naturality u₁ u₂

example {f f' : a ⟶ b} {g g' : b ⟶ c} (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    letI := GrayCategory.toTricategoryCells B
    ((𝟙 a ◁ₜ u₁) ⊗ₜ u₂) ◁ (TricategoryCells.leftUnitorComp f' g').hom ≫
        lUnitTgtNat u₁ u₂ =
      lUnitSrcNat u₁ u₂ ≫
        (TricategoryCells.leftUnitorComp f g).hom ▷ (u₁ ⊗ₜ u₂) := by
  let := GrayCategory.toTricategoryCells B
  exact TricategoryCells.leftUnitorComp_naturality u₁ u₂

example {f f' : a ⟶ b} {g g' : b ⟶ c} (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    letI := GrayCategory.toTricategoryCells B
    (u₁ ⊗ₜ u₂) ◁ (TricategoryCells.rightUnitorComp f' g').hom ≫
        rUnitTgtNat u₁ u₂ =
      rUnitSrcNat u₁ u₂ ≫
        (TricategoryCells.rightUnitorComp f g).hom ▷ (u₁ ⊗ₜ (u₂ ▷ₜ 𝟙 c)) := by
  let := GrayCategory.toTricategoryCells B
  exact TricategoryCells.rightUnitorComp_naturality u₁ u₂

example : Tricategory.{x, w, v, u} B :=
  GrayCategory.toTricategory B

example : (GrayCategory.toTricategory B).toTricategoryCells =
    GrayCategory.toTricategoryCells B :=
  GrayCategory.toTricategory_toTricategoryCells

example {e z : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    letI := GrayCategory.toTricategory B
    TricategoryCells.k5Left f g h i j = TricategoryCells.k5Right f g h i j := by
  let := GrayCategory.toTricategory B
  exact Tricategory.k5 f g h i j

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    letI := GrayCategory.toTricategory B
    TricategoryCells.unit₂Left f g h = TricategoryCells.unit₂Right f g h := by
  let := GrayCategory.toTricategory B
  exact Tricategory.unit_left f g h

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    letI := GrayCategory.toTricategory B
    TricategoryCells.unit₃Left f g h = TricategoryCells.unit₃Right f g h := by
  let := GrayCategory.toTricategory B
  exact Tricategory.unit_right f g h

/-! ## Axiom-footprint regressions -/

/-- info: 'CategoryTheory.GrayCategory.toTricategoryStruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrayCategory.toTricategoryStruct

/-- info: 'CategoryTheory.GrayCategory.toTricategoryData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrayCategory.toTricategoryData

/-- info: 'CategoryTheory.GrayCategory.toTricategoryCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrayCategory.toTricategoryCells

/-- info: 'CategoryTheory.GrayCategory.toTricategory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrayCategory.toTricategory

end

end CategoryTheory.GrayTricategoryTests
