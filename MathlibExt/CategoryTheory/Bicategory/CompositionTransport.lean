/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Products.Basic

/-!
# Composition transport in a genuine bicategory

The object and Hom-category carriers stay fixed. An actual new binary
composition functor is compared with the old one by specified natural Isos.
The original coherence maps are transported through those maps; their laws
are derived from the genuine original bicategory.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Bicategory
namespace CategoryTheory.Bicategory.CompositionTransport
variable {B : Type u} [Bicategory.{w,v} B]

/-- The original bicategorical horizontal composition as an ordinary bifunctor. -/
def original (a b c : B) : (a ⟶ b) × (b ⟶ c) ⥤ (a ⟶ c) where
  obj f := f.1 ≫ f.2
  map {f g} η := η.1 ▷ f.2 ≫ g.1 ◁ η.2
  map_id f := by simp
  map_comp {f g h} η θ := by
    change (η.1 ≫ θ.1) ▷ f.2 ≫ h.1 ◁ (η.2 ≫ θ.2) =
      (η.1 ▷ f.2 ≫ g.1 ◁ η.2) ≫ (θ.1 ▷ g.2 ≫ h.1 ◁ θ.2)
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    have hx := Bicategory.whisker_exchange θ.1 η.2
    simpa only [Category.assoc] using congrArg
      (fun k => η.1 ▷ f.2 ≫ k ≫ h.1 ◁ θ.2) hx.symm

/-- Actual replacement composition functors with natural comparisons from original composition. -/
structure Data where
  /-- The specified new binary composition on original Hom categories. -/
  composition : ∀ a b c : B, (a ⟶ b) × (b ⟶ c) ⥤ (a ⟶ c)
  /-- The actual natural binary comparison; no coherence equations are a premise. -/
  comparison : ∀ a b c : B, original a b c ≅ composition a b c

/-- A tagged object wrapper keeps each original object individually. -/
structure Obj (d : Data (B := B)) where
  /-- The original object. -/
  value : B

private theorem conjugatedUnitMap {D : Type u} [Category.{w} D] {A A' B B' X Y : D}
    (i : A ≅ A') (j : B ≅ B') (l : A ≅ X) (r : B ≅ Y) (η : X ⟶ Y) :
    i.inv ≫ (l.hom ≫ η ≫ r.inv) ≫ j.hom =
      (i.symm ≪≫ l).hom ≫ η ≫ (j.symm ≪≫ r).inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]

namespace Obj
variable (d : Data (B := B))

/-- The new category structure retains original Hom objects and original identity one-cells. -/
instance categoryStruct : CategoryStruct.{v} (Obj d) where
  Hom a b := a.value ⟶ b.value
  id a := 𝟙 a.value
  comp {a b c} f g := (d.composition a.value b.value c.value).obj (f,g)

/-- Its two-cell category is exactly the original Hom category. -/
instance homCategory (a b : Obj d) : Category.{w} (a ⟶ b) := inferInstanceAs (Category (a.value ⟶ b.value))

/-- New left whiskering is the actual replacement binary functor's map. -/
def whiskerLeft {a b c : Obj d} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    f ≫ g ⟶ f ≫ h := (d.composition a.value b.value c.value).map (𝟙 f,η)

/-- New right whiskering is the same replacement functor at the other factor. -/
def whiskerRight {a b c : Obj d} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    f ≫ h ⟶ g ≫ h := (d.composition a.value b.value c.value).map (η,𝟙 h)

/-- The binary comparison component retains the original original one-morphisms. -/
def binary {a b c : Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g : a.value ⟶ c.value) ≅ (d.composition a.value b.value c.value).obj (f,g) :=
  (d.comparison a.value b.value c.value).app (f,g)

/-- The specified binary comparison at the actual original pair. -/
def comparison {a b c : Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    (original a.value b.value c.value).obj (f,g) ≅
      (d.composition a.value b.value c.value).obj (f,g) :=
  (d.comparison a.value b.value c.value).app (f,g)

/-- The transported left unitor retains the same original identity one-morphism. -/
def leftUnitor {a b : Obj d} (f : a ⟶ b) :
    (d.composition a.value a.value b.value).obj (𝟙 a.value,f) ≅ f :=
  (comparison d (𝟙 a.value) f).symm ≪≫ (λ_ f)

/-- The transported right unitor retains the same original identity one-morphism. -/
def rightUnitor {a b : Obj d} (f : a ⟶ b) :
    (d.composition a.value b.value b.value).obj (f,𝟙 b.value) ≅ f :=
  (comparison d f (𝟙 b.value)).symm ≪≫ (ρ_ f)

/-- The original three-input composition transported to the new left iteration. -/
def leftChart {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (original a.value c.value e.value).obj ((original a.value b.value c.value).obj (f,g),h) ≅
      (d.composition a.value c.value e.value).obj
        ((d.composition a.value b.value c.value).obj (f,g),h) :=
  whiskerRightIso (comparison d f g) h ≪≫
    comparison d ((d.composition a.value b.value c.value).obj (f,g)) h

/-- The original three-input composition transported to the new right iteration. -/
def rightChart {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (original a.value b.value e.value).obj (f,(original b.value c.value e.value).obj (g,h)) ≅
      (d.composition a.value b.value e.value).obj
        (f,(d.composition b.value c.value e.value).obj (g,h)) :=
  whiskerLeftIso f (comparison d g h) ≪≫
    comparison d f ((d.composition b.value c.value e.value).obj (g,h))

/-- The transported associator is the same original associator between the two actual charts. -/
def associator {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (d.composition a.value c.value e.value).obj ((d.composition a.value b.value c.value).obj (f,g),h) ≅
      (d.composition a.value b.value e.value).obj (f,(d.composition b.value c.value e.value).obj (g,h)) :=
  (leftChart d f g h).symm ≪≫ (α_ f g h) ≪≫ rightChart d f g h

/-- The new binary maps preserve the original two-cell maps under their actual comparisons. -/
theorem map_naturality {a b c : Obj d} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (original a.value b.value c.value).map (η,θ) ≫ (comparison d f' g').hom =
      (comparison d f g).hom ≫ (d.composition a.value b.value c.value).map (η,θ) :=
  (d.comparison a.value b.value c.value).hom.naturality (X := (f,g)) (Y := (f',g')) (η,θ)

/-- The same actual binary comparison converts new left whiskering to original left whiskering. -/
theorem whiskerLeft_eq {a b c : Obj d} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    whiskerLeft d f η = (comparison d f g).inv ≫ f ◁ η ≫ (comparison d f h).hom := by
  have hn := map_naturality d (𝟙 f) η
  simp only [original, Bicategory.id_whiskerRight, Category.id_comp] at hn
  apply (cancel_epi (comparison d f g).hom).mp
  rw [← Category.assoc (comparison d f g).hom (comparison d f g).inv,
    Iso.hom_inv_id, Category.id_comp]
  exact hn.symm

/-- The same actual comparison also converts new right whiskering to original right whiskering. -/
theorem whiskerRight_eq {a b c : Obj d} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    whiskerRight d η h = (comparison d f h).inv ≫ η ▷ h ≫ (comparison d g h).hom := by
  have hn := map_naturality d η (𝟙 h)
  simp only [original, Bicategory.whiskerLeft_id, Category.comp_id] at hn
  apply (cancel_epi (comparison d f h).hom).mp
  rw [← Category.assoc (comparison d f h).hom (comparison d f h).inv,
    Iso.hom_inv_id, Category.id_comp]
  exact hn.symm

/-- Replacement left whiskering preserves identities by the actual binary functor law. -/
theorem whiskerLeft_id {a b c : Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    whiskerLeft d f (𝟙 g) = 𝟙 ((d.composition a.value b.value c.value).obj (f,g)) :=
  (d.composition a.value b.value c.value).map_id (f,g)

/-- Replacement left whiskering preserves original vertical composition. -/
theorem whiskerLeft_comp {a b c : Obj d} (f : a ⟶ b) {g h i : b ⟶ c}
    (η : g ⟶ h) (θ : h ⟶ i) :
    whiskerLeft d f (η ≫ θ) = whiskerLeft d f η ≫ whiskerLeft d f θ := by
  have hmap := (d.composition a.value b.value c.value).map_comp
    (show (f,g) ⟶ (f,h) from (𝟙 f,η)) (show (f,h) ⟶ (f,i) from (𝟙 f,θ))
  have hp : (show (f,g) ⟶ (f,h) from (𝟙 f,η)) ≫ (show (f,h) ⟶ (f,i) from (𝟙 f,θ)) =
      (show (f,g) ⟶ (f,i) from (𝟙 f,η ≫ θ)) := Prod.ext (Category.id_comp _) rfl
  exact (congrArg (d.composition a.value b.value c.value).map hp).symm.trans hmap

/-- Replacement right whiskering preserves identities. -/
theorem id_whiskerRight {a b c : Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    whiskerRight d (𝟙 f) g = 𝟙 ((d.composition a.value b.value c.value).obj (f,g)) :=
  (d.composition a.value b.value c.value).map_id (f,g)

/-- Replacement right whiskering preserves original vertical composition. -/
theorem comp_whiskerRight {a b c : Obj d} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) (i : b ⟶ c) :
    whiskerRight d (η ≫ θ) i = whiskerRight d η i ≫ whiskerRight d θ i := by
  have hmap := (d.composition a.value b.value c.value).map_comp
    (show (f,i) ⟶ (g,i) from (η,𝟙 i)) (show (g,i) ⟶ (h,i) from (θ,𝟙 i))
  have hp : (show (f,i) ⟶ (g,i) from (η,𝟙 i)) ≫ (show (g,i) ⟶ (h,i) from (θ,𝟙 i)) =
      (show (f,i) ⟶ (h,i) from (η ≫ θ,𝟙 i)) := Prod.ext rfl (Category.id_comp _)
  exact (congrArg (d.composition a.value b.value c.value).map hp).symm.trans hmap

/-- Replacement whiskering exchange is genuine functoriality of the new binary composition. -/
theorem whisker_exchange {a b c : Obj d} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    whiskerLeft d f θ ≫ whiskerRight d η i = whiskerRight d η h ≫ whiskerLeft d g θ := by
  rw [whiskerLeft,whiskerRight,whiskerLeft,whiskerRight,← Functor.map_comp,← Functor.map_comp]
  congr 1
  exact Prod.ext (Category.id_comp _ |>.trans (Category.comp_id _).symm)
    (Category.comp_id _ |>.trans (Category.id_comp _).symm)

/-- The transported left native unitor controls original identity left whiskering. -/
theorem id_whiskerLeft {a b : Obj d} {f g : a ⟶ b} (η : f ⟶ g) :
    whiskerLeft d (𝟙 a.value) η =
      (leftUnitor d f).hom ≫ η ≫ (leftUnitor d g).inv := by
  rw [whiskerLeft_eq, Bicategory.id_whiskerLeft]
  exact conjugatedUnitMap (comparison d (𝟙 a.value) f) (comparison d (𝟙 a.value) g) (λ_ f) (λ_ g) η

/-- The transported right unitor controls original identity right whiskering. -/
theorem whiskerRight_id {a b : Obj d} {f g : a ⟶ b} (η : f ⟶ g) :
    whiskerRight d η (𝟙 b.value) =
      (rightUnitor d f).hom ≫ η ≫ (rightUnitor d g).inv := by
  rw [whiskerRight_eq, Bicategory.whiskerRight_id]
  exact conjugatedUnitMap (comparison d f (𝟙 b.value)) (comparison d g (𝟙 b.value)) (ρ_ f) (ρ_ g) η

end Obj
end CategoryTheory.Bicategory.CompositionTransport
