/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransport
import Mathlib.CategoryTheory.Equivalence

/-!
# Composition on specified equivalent Hom categories

Every object of the original bicategory is retained. Each Hom category is
the specified category, with its original objects and arrows. Identities
and composition use the chosen inverse functors. The actual counits
compare their forward images with the original composition functor.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe uB vB wB vH wH

open CategoryTheory CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.HomCategoryTransport

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable (H : B → B → Type vH) [∀ a b, Category.{wH} (H a b)]

/-- Chosen local equivalences; no composition or coherence is supplied. -/
structure Data where
  /-- The full specified Hom category is equivalent to the original one. -/
  equivalence : ∀ a b : B, H a b ≌ (a ⟶ b)

variable {H}

/-- Each original object, tagged with its chosen Hom presentation. -/
structure Obj (d : Data H) where
  /-- The same original object. -/
  value : B

variable (d : Data H)

/-- The actual binary functor uses both forward actions and the chosen inverse. -/
def composition (a b c : B) : H a b × H b c ⥤ H a c :=
  ((d.equivalence a b).functor.prod (d.equivalence b c).functor ⋙
    CompositionTransport.original a b c) ⋙ (d.equivalence a c).inverse

namespace Obj

/-- The one-cell carrier is exactly the specified Hom category's object type. -/
instance categoryStruct : CategoryStruct.{vH} (Obj d) where
  Hom a b := H a.value b.value
  id a := (d.equivalence a.value a.value).inverse.obj (𝟙 a.value)
  comp {a b c} f g := (composition d a.value b.value c.value).obj (f, g)

/-- Two-cells and their vertical composition are the given category structure. -/
instance homCategory (a b : Obj d) : Category.{wH} (a ⟶ b) :=
  inferInstanceAs (Category (H a.value b.value))

/-- The full given forward functor on a native Hom category. -/
def forward (a b : Obj d) : (a ⟶ b) ⥤ (a.value ⟶ b.value) :=
  (d.equivalence a.value b.value).functor

/-- The same chosen inverse functor on the original Hom category. -/
def inverse (a b : Obj d) : (a.value ⟶ b.value) ⥤ (a ⟶ b) :=
  (d.equivalence a.value b.value).inverse

/-- Native left whiskering is the map of the actual binary functor. -/
def whiskerLeft {a b c : Obj d} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    f ≫ g ⟶ f ≫ h :=
  (composition d a.value b.value c.value).map (𝟙 f, η)

/-- Native right whiskering retains the other factor of the same binary functor. -/
def whiskerRight {a b c : Obj d} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    f ≫ h ⟶ g ≫ h :=
  (composition d a.value b.value c.value).map (η, 𝟙 h)

/-- The unit comparison is precisely the chosen counit at the original identity. -/
def identityComparison (a : Obj d) :
    (forward d a a).obj (𝟙 a) ≅ 𝟙 a.value :=
  (d.equivalence a.value a.value).counitIso.app (𝟙 a.value)

/-- The binary comparison retains the whole counit at the actual original composite. -/
def binary {a b c : Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    (forward d a c).obj (f ≫ g) ≅ (forward d a b).obj f ≫ (forward d b c).obj g :=
  (d.equivalence a.value c.value).counitIso.app
    ((forward d a b).obj f ≫ (forward d b c).obj g)

/-- The binary comparison is a full natural Iso on both given Hom categories. -/
def binaryFamilyIso (a b c : Obj d) :
    composition d a.value b.value c.value ⋙ forward d a c ≅
      (forward d a b).prod (forward d b c) ⋙
        CompositionTransport.original a.value b.value c.value :=
  let F := (forward d a b).prod (forward d b c) ⋙
    CompositionTransport.original a.value b.value c.value
  Functor.associator F (inverse d a c) (forward d a c) ≪≫
    Functor.isoWhiskerLeft F (d.equivalence a.value c.value).counitIso ≪≫ F.rightUnitor

/-- The actual binary maps satisfy the square for the same chosen counit. -/
@[reassoc]
theorem binary_naturality {a b c : Obj d} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (forward d a c).map ((composition d a.value b.value c.value).map (η, θ)) ≫
        (binary d f' g').hom =
      (binary d f g).hom ≫
        ((forward d a b).map η ▷ (forward d b c).obj g ≫
          (forward d a b).obj f' ◁ (forward d b c).map θ) :=
  (d.equivalence a.value c.value).counitIso.hom.naturality
    ((forward d a b).map η ▷ (forward d b c).obj g ≫
      (forward d a b).obj f' ◁ (forward d b c).map θ)

/-- Both arbitrary two-cell factors are identified through the actual comparison maps. -/
theorem forward_binary_map {a b c : Obj d} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (forward d a c).map ((composition d a.value b.value c.value).map (η, θ)) =
      (binary d f g).hom ≫
        ((forward d a b).map η ▷ (forward d b c).obj g ≫
          (forward d a b).obj f' ◁ (forward d b c).map θ) ≫ (binary d f' g').inv := by
  apply (cancel_mono (binary d f' g').hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    binary_naturality d η θ

/-- Forward left whiskering keeps both binary counit components. -/
theorem forward_whiskerLeft {a b c : Obj d} (f : a ⟶ b) {g h : b ⟶ c}
    (η : g ⟶ h) :
    (forward d a c).map (whiskerLeft d f η) =
      (binary d f g).hom ≫ (forward d a b).obj f ◁ (forward d b c).map η ≫
        (binary d f h).inv := by
  change (forward d a c).map
      ((composition d a.value b.value c.value).map
        (show (f, g) ⟶ (f, h) from (𝟙 f, η))) = _
  simpa only [CategoryTheory.Functor.map_id, Bicategory.id_whiskerRight,
    Category.id_comp] using forward_binary_map d (𝟙 f) η

/-- Forward right whiskering retains the independent binary counit components. -/
theorem forward_whiskerRight {a b c : Obj d} {f g : a ⟶ b}
    (η : f ⟶ g) (h : b ⟶ c) :
    (forward d a c).map (whiskerRight d η h) =
      (binary d f h).hom ≫ (forward d a b).map η ▷ (forward d b c).obj h ≫
        (binary d g h).inv := by
  change (forward d a c).map
      ((composition d a.value b.value c.value).map
        (show (f, h) ⟶ (g, h) from (η, 𝟙 h))) = _
  simpa only [CategoryTheory.Functor.map_id, Bicategory.whiskerLeft_id,
    Category.comp_id] using forward_binary_map d η (𝟙 h)

/-- Native left whiskering preserves identity two-cells. -/
theorem whiskerLeft_id {a b c : Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    whiskerLeft d f (𝟙 g) = 𝟙 (f ≫ g) :=
  (composition d a.value b.value c.value).map_id (f, g)

/-- Native left whiskering preserves every vertical composite. -/
theorem whiskerLeft_comp {a b c : Obj d} (f : a ⟶ b) {g h i : b ⟶ c}
    (η : g ⟶ h) (θ : h ⟶ i) :
    whiskerLeft d f (η ≫ θ) = whiskerLeft d f η ≫ whiskerLeft d f θ := by
  change (composition d a.value b.value c.value).map
      (show (f, g) ⟶ (f, i) from (𝟙 f, η ≫ θ)) =
    (composition d a.value b.value c.value).map (show (f, g) ⟶ (f, h) from (𝟙 f, η)) ≫
      (composition d a.value b.value c.value).map (show (f, h) ⟶ (f, i) from (𝟙 f, θ))
  have hp : (show (f, g) ⟶ (f, h) from (𝟙 f, η)) ≫
      (show (f, h) ⟶ (f, i) from (𝟙 f, θ)) =
      (show (f, g) ⟶ (f, i) from (𝟙 f, η ≫ θ)) :=
    Prod.ext (Category.id_comp _) rfl
  have hm := (composition d a.value b.value c.value).map_comp
    (show (f, g) ⟶ (f, h) from (𝟙 f, η)) (show (f, h) ⟶ (f, i) from (𝟙 f, θ))
  exact (congrArg (composition d a.value b.value c.value).map hp).symm.trans hm

/-- Native right whiskering preserves identity two-cells. -/
theorem id_whiskerRight {a b c : Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    whiskerRight d (𝟙 f) g = 𝟙 (f ≫ g) :=
  (composition d a.value b.value c.value).map_id (f, g)

/-- Native right whiskering preserves every vertical composite. -/
theorem comp_whiskerRight {a b c : Obj d} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) (i : b ⟶ c) :
    whiskerRight d (η ≫ θ) i = whiskerRight d η i ≫ whiskerRight d θ i := by
  change (composition d a.value b.value c.value).map
      (show (f, i) ⟶ (h, i) from (η ≫ θ, 𝟙 i)) =
    (composition d a.value b.value c.value).map (show (f, i) ⟶ (g, i) from (η, 𝟙 i)) ≫
      (composition d a.value b.value c.value).map (show (g, i) ⟶ (h, i) from (θ, 𝟙 i))
  have hp : (show (f, i) ⟶ (g, i) from (η, 𝟙 i)) ≫
      (show (g, i) ⟶ (h, i) from (θ, 𝟙 i)) =
      (show (f, i) ⟶ (h, i) from (η ≫ θ, 𝟙 i)) :=
    Prod.ext rfl (Category.id_comp _)
  have hm := (composition d a.value b.value c.value).map_comp
    (show (f, i) ⟶ (g, i) from (η, 𝟙 i)) (show (g, i) ⟶ (h, i) from (θ, 𝟙 i))
  exact (congrArg (composition d a.value b.value c.value).map hp).symm.trans hm

/-- Exchange follows from the two equal product-category factorizations. -/
theorem whisker_exchange {a b c : Obj d} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    whiskerLeft d f θ ≫ whiskerRight d η i =
      whiskerRight d η h ≫ whiskerLeft d g θ := by
  have hl := (composition d a.value b.value c.value).map_comp
    (show (f, h) ⟶ (f, i) from (𝟙 f, θ)) (show (f, i) ⟶ (g, i) from (η, 𝟙 i))
  have hr := (composition d a.value b.value c.value).map_comp
    (show (f, h) ⟶ (g, h) from (η, 𝟙 h)) (show (g, h) ⟶ (g, i) from (𝟙 g, θ))
  have hp : (show (f, h) ⟶ (f, i) from (𝟙 f, θ)) ≫
      (show (f, i) ⟶ (g, i) from (η, 𝟙 i)) =
      (show (f, h) ⟶ (g, h) from (η, 𝟙 h)) ≫
        (show (g, h) ⟶ (g, i) from (𝟙 g, θ)) := by
    exact Prod.ext ((Category.id_comp η).trans (Category.comp_id η).symm)
      ((Category.comp_id θ).trans (Category.id_comp θ).symm)
  exact hl.symm.trans ((congrArg (composition d a.value b.value c.value).map hp).trans hr)

end Obj

end CategoryTheory.Bicategory.HomCategoryTransport
