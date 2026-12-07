/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans

/-!
# Tricategories

Gurski Definition 3.1.2: objects, hom-bicategories, `⊗ : T(b,c) × T(a,b) ⥤ᵖ T(a,c)` as
pseudofunctor, associator and unitors as adjoint equivalences, modifications `π, μ, λ, ρ`,
three axioms on `K₅` and units. Diagrammatic composition; Gurski's second unit diagram is our
`unit₃`, third is `unit₂`. Gurski states axiom 1 in `T(a₁,a₅)` but with five 1-cells the correct
target is `T(a₁,a₆)`. `TricategoryStruct` extends `Quiver.{v}` so 1-cells live in `Type v` with no
successor; hom bicategory has type `Bicategory.{x,w}`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor Pseudofunctor.StrongTrans

universe x w v u

/-!
## Underlying structure
-/

set_option linter.checkUnivs false in
/-- The data underlying a tricategory: hom-bicategories, units, and composition pseudofunctor. -/
class TricategoryStruct (B : Type u) extends Quiver.{v} B where
  /-- Each hom-type carries a bicategory structure. -/
  homBicategory (a b : B) : Bicategory.{x, w} (a ⟶ b) := by infer_instance
  /-- Unit 1-cell at an object. -/
  id' (a : B) : a ⟶ a
  /-- Composition pseudofunctor `⊗`. -/
  comp' {a b c : B} : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c)

attribute [instance] TricategoryStruct.toQuiver
attribute [instance_reducible, instance] TricategoryStruct.homBicategory

namespace TricategoryStruct

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B]

/-- Category structure underlying a tricategory. -/
instance (priority := 100) toCategoryStruct : CategoryStruct B where
  id := TricategoryStruct.id'
  comp f g := TricategoryStruct.comp'.obj (f, g)

section

variable {a b c : B}

/-- Whiskering a 2-cell on the left by a 1-cell, notation `f ◁ₜ η`. -/
abbrev whiskerLeft₂ (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) : f ≫ g ⟶ f ≫ h :=
  comp'.map (𝟙 f, η)

/-- Whiskering a 2-cell on the right by a 1-cell, notation `η ▷ₜ h`. -/
abbrev whiskerRight₂ {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) : f ≫ h ⟶ g ≫ h :=
  comp'.map (η, 𝟙 h)

/-- Tensor product of 2-cells, notation `η ⊗ₜ θ`. -/
abbrev tensor₂ {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    f ≫ g ⟶ f' ≫ g' :=
  comp'.map (η, θ)

end

@[inherit_doc] scoped infixr:81 " ◁ₜ " => TricategoryStruct.whiskerLeft₂
@[inherit_doc] scoped infixl:81 " ▷ₜ " => TricategoryStruct.whiskerRight₂
@[inherit_doc] scoped infixr:70 " ⊗ₜ " => TricategoryStruct.tensor₂

/-- `T(a,b) × T(b,c) × T(c,d)`. -/
abbrev Hom₃ (B : Type u) [Quiver.{v} B] (a b c d : B) := (a ⟶ b) × (b ⟶ c) × (c ⟶ d)

/-- `T(a,b) × T(b,c) × T(c,d) × T(d,e)`. -/
abbrev Hom₄ (B : Type u) [Quiver.{v} B] (a b c d e : B) := (a ⟶ b) × (b ⟶ c) × (c ⟶ d) × (d ⟶ e)

variable (a b c d : B)

/-- Left-associated composition `(f,g,h) ↦ (f ≫ g) ≫ h`. -/
def compL : Hom₃ B a b c d ⥤ᵖ (a ⟶ d) :=
  (Pseudofunctor.unassoc _ _ _).comp
    ((Pseudofunctor.prodMap comp' (Pseudofunctor.id _)).comp comp')

/-- Right-associated composition `(f,g,h) ↦ f ≫ (g ≫ h)`. -/
def compR : Hom₃ B a b c d ⥤ᵖ (a ⟶ d) :=
  (Pseudofunctor.prodMap (Pseudofunctor.id _) comp').comp comp'

/-- Left unitor pseudofunctor `f ↦ 𝟙 ≫ f`. -/
def unitL : (a ⟶ b) ⥤ᵖ (a ⟶ b) :=
  (Bicategory.Prod.sectR (𝟙 a) (a ⟶ b)).toPseudofunctor.comp comp'

/-- Right unitor pseudofunctor `f ↦ f ≫ 𝟙`. -/
def unitR : (a ⟶ b) ⥤ᵖ (a ⟶ b) :=
  (Bicategory.Prod.sectL (a ⟶ b) (𝟙 b)).toPseudofunctor.comp comp'

/-- Pre-composition pseudofunctor `g ↦ f ≫ g`. -/
def preComp {a b : B} (f : a ⟶ b) (c : B) : (b ⟶ c) ⥤ᵖ (a ⟶ c) :=
  (Bicategory.Prod.sectR f (b ⟶ c)).toPseudofunctor.comp comp'

/-- Post-composition pseudofunctor `f ↦ f ≫ h`. -/
def postComp (a : B) {b c : B} (h : b ⟶ c) : (a ⟶ b) ⥤ᵖ (a ⟶ c) :=
  (Bicategory.Prod.sectL (a ⟶ b) h).toPseudofunctor.comp comp'

variable {a b c d}

@[simp] lemma compL_obj (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (compL a b c d).obj (f, g, h) = (f ≫ g) ≫ h := rfl

@[simp] lemma compR_obj (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (compR a b c d).obj (f, g, h) = f ≫ (g ≫ h) := rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma compL_map_component
    {X Y : Hom₃ B a b c d} (f : X ⟶ Y) :
    (compL a b c d).map f =
      (show (compL a b c d).obj X ⟶ (compL a b c d).obj Y from
        comp'.map
          (Prod.mkHom
            (comp'.map
              (Prod.mkHom f.1 f.2.1 :
                (X.1, X.2.1) ⟶ (Y.1, Y.2.1)))
            f.2.2)) := by
  rcases f with ⟨f₁, f₂, f₃⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma compR_map_component
    {X Y : Hom₃ B a b c d} (f : X ⟶ Y) :
    (compR a b c d).map f =
      (show (compR a b c d).obj X ⟶ (compR a b c d).obj Y from
        comp'.map
          (Prod.mkHom f.1
            (comp'.map (Prod.mkHom f.2.1 f.2.2 : X.2 ⟶ Y.2)))) := by
  rcases f with ⟨f₁, f₂, f₃⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma compL_map₂_component
    {X Y : Hom₃ B a b c d} {f g : X ⟶ Y} (η : f ⟶ g) :
    (compL a b c d).map₂ η =
      (show (compL a b c d).map f ⟶ (compL a b c d).map g from
        comp'.map₂
          (Prod.mkHom
            (comp'.map₂
              (Prod.mkHom η.1 η.2.1 :
                ((f.1, f.2.1) : (X.1, X.2.1) ⟶ (Y.1, Y.2.1)) ⟶
                  ((g.1, g.2.1) : (X.1, X.2.1) ⟶ (Y.1, Y.2.1))))
            η.2.2)) := by
  rcases η with ⟨η₁, η₂, η₃⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma compR_map₂_component
    {X Y : Hom₃ B a b c d} {f g : X ⟶ Y} (η : f ⟶ g) :
    (compR a b c d).map₂ η =
      (show (compR a b c d).map f ⟶ (compR a b c d).map g from
        comp'.map₂
          (Prod.mkHom η.1
            (comp'.map₂ (Prod.mkHom η.2.1 η.2.2 : f.2 ⟶ g.2)))) := by
  rcases η with ⟨η₁, η₂, η₃⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma compL_mapComp_hom_component
    {X Y Z : Hom₃ B a b c d} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((compL a b c d).mapComp f g).hom =
      (show (compL a b c d).map (f ≫ g) ⟶
          (compL a b c d).map f ≫ (compL a b c d).map g from
        comp'.map₂
            (Prod.mkHom
              ((comp'.mapComp
                ((f.1, f.2.1) : (X.1, X.2.1) ⟶ (Y.1, Y.2.1))
                ((g.1, g.2.1) : (Y.1, Y.2.1) ⟶ (Z.1, Z.2.1))).hom)
              (𝟙 (f.2.2 ≫ g.2.2))) ≫
          (comp'.mapComp
            (Prod.mkHom
              (comp'.map
                ((f.1, f.2.1) : (X.1, X.2.1) ⟶ (Y.1, Y.2.1))) f.2.2)
            (Prod.mkHom
              (comp'.map
                ((g.1, g.2.1) : (Y.1, Y.2.1) ⟶ (Z.1, Z.2.1))) g.2.2)).hom) := by
  dsimp only [compL]
  simp only [Pseudofunctor.comp_mapComp_hom_component,
    Pseudofunctor.prodMap_map,
    Pseudofunctor.prodMap_mapComp_hom,
    Pseudofunctor.unassoc_map_component,
    Pseudofunctor.unassoc_mapComp_hom_component,
    Pseudofunctor.id_map,
    Pseudofunctor.id_mapComp_hom,
    PrelaxFunctor.map₂_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma compL_mapComp_inv_component
    {X Y Z : Hom₃ B a b c d} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((compL a b c d).mapComp f g).inv =
      (show (compL a b c d).map f ≫ (compL a b c d).map g ⟶
          (compL a b c d).map (f ≫ g) from
        (comp'.mapComp
            (Prod.mkHom
              (comp'.map
                ((f.1, f.2.1) : (X.1, X.2.1) ⟶ (Y.1, Y.2.1))) f.2.2)
            (Prod.mkHom
              (comp'.map
                ((g.1, g.2.1) : (Y.1, Y.2.1) ⟶ (Z.1, Z.2.1))) g.2.2)).inv ≫
          comp'.map₂
            (Prod.mkHom
              ((comp'.mapComp
                ((f.1, f.2.1) : (X.1, X.2.1) ⟶ (Y.1, Y.2.1))
                ((g.1, g.2.1) : (Y.1, Y.2.1) ⟶ (Z.1, Z.2.1))).inv)
              (𝟙 (f.2.2 ≫ g.2.2)))) := by
  dsimp only [compL]
  simp only [Pseudofunctor.comp_mapComp_inv_component,
    Pseudofunctor.prodMap_map,
    Pseudofunctor.prodMap_mapComp_inv,
    Pseudofunctor.unassoc_map_component,
    Pseudofunctor.unassoc_mapComp_inv_component,
    Pseudofunctor.id_map,
    Pseudofunctor.id_mapComp_inv,
    PrelaxFunctor.map₂_id, Category.comp_id]

section CompRCompositors

variable {a b c d : B}

/-- The forward compositor of right-associated composition uses its two actual comparisons. -/
theorem compR_mapComp_hom_component
    {X Y Z : Hom₃ B a b c d} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((compR a b c d).mapComp f g).hom =
      (show (compR a b c d).map (f ≫ g) ⟶
          (compR a b c d).map f ≫ (compR a b c d).map g from
        comp'.map₂
          (Prod.mkHom (𝟙 (f.1 ≫ g.1))
            ((comp'.mapComp
              ((f.2.1, f.2.2) : X.2 ⟶ Y.2)
              ((g.2.1, g.2.2) : Y.2 ⟶ Z.2)).hom)) ≫
          (comp'.mapComp
            (Prod.mkHom f.1 (comp'.map ((f.2.1, f.2.2) : X.2 ⟶ Y.2)))
            (Prod.mkHom g.1 (comp'.map ((g.2.1, g.2.2) : Y.2 ⟶ Z.2)))).hom) := by
  rcases f with ⟨f₁, f₂, f₃⟩
  rcases g with ⟨g₁, g₂, g₃⟩
  dsimp only [compR]
  simp only [Pseudofunctor.comp_mapComp_hom_component,
    Pseudofunctor.prodMap_map, Pseudofunctor.prodMap_mapComp_hom,
    Pseudofunctor.id_map, Pseudofunctor.id_mapComp_hom]
  rfl

/-- Its independent inverse comparison is retained in the reverse composite order. -/
theorem compR_mapComp_inv_component
    {X Y Z : Hom₃ B a b c d} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((compR a b c d).mapComp f g).inv =
      (show (compR a b c d).map f ≫ (compR a b c d).map g ⟶
          (compR a b c d).map (f ≫ g) from
        (comp'.mapComp
          (Prod.mkHom f.1 (comp'.map ((f.2.1, f.2.2) : X.2 ⟶ Y.2)))
          (Prod.mkHom g.1 (comp'.map ((g.2.1, g.2.2) : Y.2 ⟶ Z.2)))).inv ≫
        comp'.map₂
          (Prod.mkHom (𝟙 (f.1 ≫ g.1))
            ((comp'.mapComp
              ((f.2.1, f.2.2) : X.2 ⟶ Y.2)
              ((g.2.1, g.2.2) : Y.2 ⟶ Z.2)).inv))) := by
  rcases f with ⟨f₁, f₂, f₃⟩
  rcases g with ⟨g₁, g₂, g₃⟩
  dsimp only [compR]
  simp only [Pseudofunctor.comp_mapComp_inv_component,
    Pseudofunctor.prodMap_map, Pseudofunctor.prodMap_mapComp_inv,
    Pseudofunctor.id_map, Pseudofunctor.id_mapComp_inv]
  rfl

end CompRCompositors

@[simp] lemma unitL_obj (f : a ⟶ b) : (unitL a b).obj f = 𝟙 a ≫ f := rfl

@[simp] lemma unitR_obj (f : a ⟶ b) : (unitR a b).obj f = f ≫ 𝟙 b := rfl

@[simp] lemma preComp_obj {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (preComp f c).obj g = f ≫ g := rfl

@[simp] lemma preComp_map {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    (preComp f c).map η = f ◁ₜ η := rfl

@[simp] lemma postComp_obj {a b c : B} (f : a ⟶ b) (h : b ⟶ c) :
    (postComp a h).obj f = f ≫ h := rfl

@[simp] lemma postComp_map {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (postComp a h).map η = η ▷ₜ h := rfl

@[simp] lemma preComp_id (a b : B) : preComp (𝟙 a) b = unitL a b := rfl

@[simp] lemma postComp_id (a b : B) : postComp a (𝟙 b) = unitR a b := rfl

end TricategoryStruct

/-!
## Associativity and unit adjoint equivalences
-/

open TricategoryStruct

set_option linter.checkUnivs false in
/-- Tricategory structure with associator and unitors as adjoint equivalences. -/
class TricategoryData (B : Type u) extends TricategoryStruct.{x, w, v} B where
  /-- Associator `a : ⊗ ∘ (⊗ × 1) ≌ ⊗ ∘ (1 × ⊗)`. -/
  associator {a b c d : B} : Bicategory.Equivalence (compL a b c d) (compR a b c d)
  /-- Left unitor `l : ⊗ ∘ (I × 1) ≌ 1`. -/
  leftUnitor {a b : B} : Bicategory.Equivalence (unitL a b) (Pseudofunctor.id (a ⟶ b))
  /-- Right unitor `r : ⊗ ∘ (1 × I) ≌ 1`. -/
  rightUnitor {a b : B} : Bicategory.Equivalence (unitR a b) (Pseudofunctor.id (a ⟶ b))

namespace TricategoryData

open TricategoryStruct

variable {B : Type u} [TricategoryData.{x, w, v, u} B]

section

variable {a b c d : B}

/-- Component of associator at a triple, notation `α_ₜ`. -/
abbrev assoc₂ (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : (f ≫ g) ≫ h ⟶ f ≫ (g ≫ h) :=
  (associator.hom.app (f, g, h) : _)

/-- Component of left unitor, notation `λ_ₜ`. -/
abbrev lUnit₂ (f : a ⟶ b) : 𝟙 a ≫ f ⟶ f := (leftUnitor.hom.app f : _)

/-- Inverse component of left unitor. -/
abbrev lUnit₂Inv (f : a ⟶ b) : f ⟶ 𝟙 a ≫ f := (leftUnitor.inv.app f : _)

/-- Component of right unitor, notation `ρ_ₜ`. -/
abbrev rUnit₂ (f : a ⟶ b) : f ≫ 𝟙 b ⟶ f := (rightUnitor.hom.app f : _)

/-- Inverse component of right unitor, Gurski's `r•`. -/
abbrev rUnit₂Inv (f : a ⟶ b) : f ⟶ f ≫ 𝟙 b := (rightUnitor.inv.app f : _)

end

@[inherit_doc] scoped notation "α_ₜ" => TricategoryData.assoc₂
@[inherit_doc] scoped notation "λ_ₜ" => TricategoryData.lUnit₂
@[inherit_doc] scoped notation "ρ_ₜ" => TricategoryData.rUnit₂

end TricategoryData

/-!
### Whiskering of 3-cells and constraint cells of ⊗
-/

namespace TricategoryStruct

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B] {a b c : B}

/-- Whiskering a 3-cell on the left, notation `f ◁◁ₜ Γ`. -/
abbrev whiskerLeft₃ (f : a ⟶ b) {g h : b ⟶ c} {η θ : g ⟶ h} (Γ : η ⟶ θ) :
    f ◁ₜ η ⟶ f ◁ₜ θ :=
  comp'.map₂ (𝟙 (𝟙 f), Γ)

/-- Whiskering a 3-cell on the right, notation `Γ ▷▷ₜ h`. -/
abbrev whiskerRight₃ {f g : a ⟶ b} {η θ : f ⟶ g} (Γ : η ⟶ θ) (h : b ⟶ c) :
    η ▷ₜ h ⟶ θ ▷ₜ h :=
  comp'.map₂ (Γ, 𝟙 (𝟙 h))

@[inherit_doc] scoped infixr:81 " ◁◁ₜ " => TricategoryStruct.whiskerLeft₃
@[inherit_doc] scoped infixl:81 " ▷▷ₜ " => TricategoryStruct.whiskerRight₃

/-- Precomposition maps a 3-cell by the existing structural left whisker. -/
@[simp] lemma preComp_map₂ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η θ : g ⟶ h}
    (Γ : η ⟶ θ) : (preComp f c).map₂ Γ = whiskerLeft₃ f Γ := rfl

/-- Postcomposition maps a 3-cell by the existing structural right whisker. -/
@[simp] lemma postComp_map₂ {a b c : B} {f g : a ⟶ b} {η θ : f ⟶ g}
    (Γ : η ⟶ θ) (h : b ⟶ c) : (postComp a h).map₂ Γ = whiskerRight₃ Γ h := rfl

/-- Unit constraint of `⊗` in second slot. -/
def whiskerLeftId (f : a ⟶ b) (g : b ⟶ c) : f ◁ₜ 𝟙 g ≅ 𝟙 (f ≫ g) := comp'.mapId (f, g)

/-- Unit constraint of `⊗` in first slot. -/
def whiskerRightId (f : a ⟶ b) (g : b ⟶ c) : 𝟙 f ▷ₜ g ≅ 𝟙 (f ≫ g) := comp'.mapId (f, g)

/-- Composition constraint of `⊗` in second slot. -/
def whiskerLeftComp (f : a ⟶ b) {g h k : b ⟶ c} (u : g ⟶ h) (v : h ⟶ k) :
    f ◁ₜ (u ≫ v) ≅ (f ◁ₜ u) ≫ (f ◁ₜ v) :=
  comp'.map₂Iso ((λ_ (𝟙 f)).symm.prod (Iso.refl (u ≫ v))) ≪≫
    comp'.mapComp (a := (f, g)) (b := (f, h)) (c := (f, k)) (𝟙 f, u) (𝟙 f, v)

/-- Composition constraint of `⊗` in first slot. -/
def whiskerRightComp {f g k : a ⟶ b} (u : f ⟶ g) (v : g ⟶ k) (h : b ⟶ c) :
    (u ≫ v) ▷ₜ h ≅ (u ▷ₜ h) ≫ (v ▷ₜ h) :=
  comp'.map₂Iso ((Iso.refl (u ≫ v)).prod (λ_ (𝟙 h)).symm) ≪≫
    comp'.mapComp (a := (f, h)) (b := (g, h)) (c := (k, h)) (u, 𝟙 h) (v, 𝟙 h)

/-- The complete structural left compositor splits a three-factor word. -/
protected def whiskerLeftComp₃ {a b c : B} (f : a ⟶ b) {g h k l : b ⟶ c}
    (p : g ⟶ h) (q : h ⟶ k) (r : k ⟶ l) :
    f ◁ₜ (p ≫ q ≫ r) ≅ (f ◁ₜ p) ≫ (f ◁ₜ q) ≫ (f ◁ₜ r) :=
  whiskerLeftComp f p (q ≫ r) ≪≫ whiskerLeftIso (f ◁ₜ p) (whiskerLeftComp f q r)

/-- The complete structural right compositor splits a three-factor word. -/
protected def whiskerRightComp₃ {a b c : B} {f g h k : a ⟶ b}
    (p : f ⟶ g) (q : g ⟶ h) (r : h ⟶ k) (i : b ⟶ c) :
    (p ≫ q ≫ r) ▷ₜ i ≅ (p ▷ₜ i) ≫ (q ▷ₜ i) ≫ (r ▷ₜ i) :=
  whiskerRightComp p (q ≫ r) i ≪≫ whiskerLeftIso (p ▷ₜ i) (whiskerRightComp q r i)

/-- The full value of the structural threefold left compositor. -/
theorem whiskerLeftComp₃_eq {a b c : B} (f : a ⟶ b) {g h k l : b ⟶ c}
    (p : g ⟶ h) (q : h ⟶ k) (r : k ⟶ l) :
    TricategoryStruct.whiskerLeftComp₃ f p q r =
      whiskerLeftComp f p (q ≫ r) ≪≫ whiskerLeftIso (f ◁ₜ p) (whiskerLeftComp f q r) := rfl

/-- The full value of the structural threefold right compositor. -/
theorem whiskerRightComp₃_eq {a b c : B} {f g h k : a ⟶ b}
    (p : f ⟶ g) (q : g ⟶ h) (r : h ⟶ k) (i : b ⟶ c) :
    TricategoryStruct.whiskerRightComp₃ p q r i =
      whiskerRightComp p (q ≫ r) i ≪≫ whiskerLeftIso (p ▷ₜ i) (whiskerRightComp q r i) := rfl

/-- The complete left-whiskering comparison is canonical precomposition's compositor. -/
theorem whiskerLeftComp_eq (f : a ⟶ b) {p q r : b ⟶ c}
    (u : p ⟶ q) (v : q ⟶ r) :
    whiskerLeftComp f u v = (preComp f c).mapComp u v := by
  let N : f ⟶ f := 𝟙 f
  let C : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c) :=
    comp' (B := B) (a := a) (b := b) (c := c)
  let K := C.mapComp (a := (f, p)) (b := (f, q)) (c := (f, r)) (N, u) (N, v)
  have hUnit : (λ_ N) = (ρ_ N) := by
    apply Iso.ext
    exact Bicategory.unitors_equal (a := f)
  change C.map₂Iso (a := (f, p)) (b := (f, r))
      (f := (N, u ≫ v)) (g := (N ≫ N, u ≫ v))
      ((λ_ N).symm.prod (Iso.refl (u ≫ v))) ≪≫ K =
    C.map₂Iso (a := (f, p)) (b := (f, r))
      (f := (N, u ≫ v)) (g := (N ≫ N, u ≫ v))
      ((ρ_ N).symm.prod (Iso.refl (u ≫ v))) ≪≫ K
  exact congrArg
    (fun E : (N ≫ N) ≅ N =>
      C.map₂Iso (a := (f, p)) (b := (f, r))
        (f := (N, u ≫ v)) (g := (N ≫ N, u ≫ v))
        (E.symm.prod (Iso.refl (u ≫ v))) ≪≫ K) hUnit

/-- The complete right-whiskering comparison is canonical postcomposition's compositor. -/
theorem whiskerRightComp_eq {p q r : a ⟶ b}
    (u : p ⟶ q) (v : q ⟶ r) (h : b ⟶ c) :
    whiskerRightComp u v h = (postComp a h).mapComp u v := by
  apply Iso.ext
  rfl

/-- Tensor of a naturality square in first slot with a 2-cell in second. -/
def squareTensorRight {m n m' n' : a ⟶ b} {p : m ⟶ m'} {q : m' ⟶ n'} {p' : m ⟶ n} {q' : n ⟶ n'}
    (s : p ≫ q ≅ p' ≫ q') {x y : b ⟶ c} (w : x ⟶ y) :
    (p ⊗ₜ w) ≫ (q ▷ₜ y) ≅ (p' ▷ₜ x) ≫ (q' ⊗ₜ w) :=
  (comp'.mapComp (a := (m, x)) (b := (m', y)) (c := (n', y)) (p, w) (q, 𝟙 y)).symm ≪≫
    comp'.map₂Iso (s.prod (ρ_ w ≪≫ (λ_ w).symm)) ≪≫
    comp'.mapComp (a := (m, x)) (b := (n, x)) (c := (n', y)) (p', 𝟙 x) (q', w)

/-- Tensor of a 2-cell in first slot with naturality square in second. -/
def squareTensorLeft {x y : a ⟶ b} (w : x ⟶ y) {m n m' n' : b ⟶ c}
    {p : m ⟶ m'} {q : m' ⟶ n'} {p' : m ⟶ n} {q' : n ⟶ n'} (s : p ≫ q ≅ p' ≫ q') :
    (w ⊗ₜ p) ≫ (y ◁ₜ q) ≅ (x ◁ₜ p') ≫ (w ⊗ₜ q') :=
  (comp'.mapComp (a := (x, m)) (b := (y, m')) (c := (y, n')) (w, p) (𝟙 y, q)).symm ≪≫
    comp'.map₂Iso ((ρ_ w ≪≫ (λ_ w).symm).prod s) ≪≫
    comp'.mapComp (a := (x, m)) (b := (x, n)) (c := (y, n')) (𝟙 x, p') (w, q')

end TricategoryStruct

section WhiskeringComparisons

open TricategoryStruct

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B] {a b c : B}
variable (f : a ⟶ b) (c : B)

lemma preComp_mapId_hom (g : b ⟶ c) :
    (whiskerLeftId f g).hom = ((preComp f c).mapId g).hom := by
  have key : (𝟙 (comp'.map (𝟙 ((f, g) : (a ⟶ b) × (b ⟶ c)))) ≫ (comp'.mapId (f, g)).hom)
      = (comp'.mapId (f, g)).hom := Category.id_comp _
  have key2 : comp'.map₂ (𝟙 (𝟙 ((f, g) : (a ⟶ b) × (b ⟶ c))))
      = 𝟙 (comp'.map (𝟙 ((f, g) : (a ⟶ b) × (b ⟶ c)))) := PrelaxFunctor.map₂_id _ _
  exact ((congrArg (· ≫ (comp'.mapId (f, g)).hom) key2).trans key).symm

lemma preComp_mapId_inv (g : b ⟶ c) :
    (whiskerLeftId f g).inv = ((preComp f c).mapId g).inv := by
  have key : ((comp'.mapId (f, g)).inv ≫ 𝟙 (comp'.map (𝟙 ((f, g) : (a ⟶ b) × (b ⟶ c)))))
      = (comp'.mapId (f, g)).inv := Category.comp_id _
  have key2 : comp'.map₂ (𝟙 (𝟙 ((f, g) : (a ⟶ b) × (b ⟶ c))))
      = 𝟙 (comp'.map (𝟙 ((f, g) : (a ⟶ b) × (b ⟶ c)))) := PrelaxFunctor.map₂_id _ _
  exact ((congrArg ((comp'.mapId (f, g)).inv ≫ ·) key2).trans key).symm

lemma preComp_mapComp_hom {g h k : b ⟶ c} (u : g ⟶ h) (v : h ⟶ k) :
    (whiskerLeftComp f u v).hom = ((preComp f c).mapComp u v).hom :=
  congrArg Iso.hom (whiskerLeftComp_eq f u v)

lemma preComp_mapComp_inv {g h k : b ⟶ c} (u : g ⟶ h) (v : h ⟶ k) :
    (whiskerLeftComp f u v).inv = ((preComp f c).mapComp u v).inv :=
  congrArg Iso.inv (whiskerLeftComp_eq f u v)

variable (a : B) (h : b ⟶ c)

lemma postComp_mapId_hom (f : a ⟶ b) :
    (whiskerRightId f h).hom = ((postComp a h).mapId f).hom := by
  have key : (𝟙 (comp'.map (𝟙 ((f, h) : (a ⟶ b) × (b ⟶ c)))) ≫ (comp'.mapId (f, h)).hom)
      = (comp'.mapId (f, h)).hom := Category.id_comp _
  have key2 : comp'.map₂ (𝟙 (𝟙 ((f, h) : (a ⟶ b) × (b ⟶ c))))
      = 𝟙 (comp'.map (𝟙 ((f, h) : (a ⟶ b) × (b ⟶ c)))) := PrelaxFunctor.map₂_id _ _
  exact ((congrArg (· ≫ (comp'.mapId (f, h)).hom) key2).trans key).symm

lemma postComp_mapId_inv (f : a ⟶ b) :
    (whiskerRightId f h).inv = ((postComp a h).mapId f).inv := by
  have key : ((comp'.mapId (f, h)).inv ≫ 𝟙 (comp'.map (𝟙 ((f, h) : (a ⟶ b) × (b ⟶ c)))))
      = (comp'.mapId (f, h)).inv := Category.comp_id _
  have key2 : comp'.map₂ (𝟙 (𝟙 ((f, h) : (a ⟶ b) × (b ⟶ c))))
      = 𝟙 (comp'.map (𝟙 ((f, h) : (a ⟶ b) × (b ⟶ c)))) := PrelaxFunctor.map₂_id _ _
  exact ((congrArg ((comp'.mapId (f, h)).inv ≫ ·) key2).trans key).symm

lemma postComp_mapComp_hom {f g k : a ⟶ b} (u : f ⟶ g) (v : g ⟶ k) :
    (whiskerRightComp u v h).hom = ((postComp a h).mapComp u v).hom :=
  congrArg Iso.hom (whiskerRightComp_eq u v h)

lemma postComp_mapComp_inv {f g k : a ⟶ b} (u : f ⟶ g) (v : g ⟶ k) :
    (whiskerRightComp u v h).inv = ((postComp a h).mapComp u v).inv :=
  congrArg Iso.inv (whiskerRightComp_eq u v h)

end WhiskeringComparisons

namespace TricategoryData

open TricategoryStruct

variable {B : Type u} [TricategoryData.{x, w, v, u} B] {a b c d : B}

/-!
### Naturality of associator
-/

/-- Naturality of associator in first slot. -/
def assocNatL {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    ((η ▷ₜ g) ▷ₜ h) ≫ α_ₜ f' g h ≅ α_ₜ f g h ≫ (η ▷ₜ (g ≫ h)) :=
  have nat : ((η ▷ₜ g) ▷ₜ h) ≫ α_ₜ f' g h ≅ α_ₜ f g h ≫ comp'.map (η, 𝟙 g ▷ₜ h) :=
    (associator (a := a) (b := b) (c := c) (d := d)).hom.naturality
      (a := (f, g, h)) (b := (f', g, h)) (η, 𝟙 g, 𝟙 h)
  nat ≪≫ whiskerLeftIso _ (comp'.map₂Iso ((Iso.refl η).prod (whiskerRightId g h)))

/-- Naturality of associator in middle slot. -/
def assocNatM (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d) :
    ((f ◁ₜ η) ▷ₜ h) ≫ α_ₜ f g' h ≅ α_ₜ f g h ≫ (f ◁ₜ (η ▷ₜ h)) :=
  (associator (a := a) (b := b) (c := c) (d := d)).hom.naturality
    (a := (f, g, h)) (b := (f, g', h)) (𝟙 f, η, 𝟙 h)

/-- Naturality of associator in last slot. -/
def assocNatR (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ⟶ h') :
    ((f ≫ g) ◁ₜ η) ≫ α_ₜ f g h' ≅ α_ₜ f g h ≫ (f ◁ₜ (g ◁ₜ η)) :=
  have nat : comp'.map (𝟙 f ▷ₜ g, η) ≫ α_ₜ f g h' ≅ α_ₜ f g h ≫ (f ◁ₜ (g ◁ₜ η)) :=
    (associator (a := a) (b := b) (c := c) (d := d)).hom.naturality
      (a := (f, g, h)) (b := (f, g, h')) (𝟙 f, 𝟙 g, η)
  whiskerRightIso (comp'.map₂Iso ((whiskerRightId f g).prod (Iso.refl η))).symm _ ≪≫ nat

section Modifications

variable {e : B}

/-- Naturality of associator at triple of 2-cells. -/
def assocNat {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((u₁ ⊗ₜ u₂) ⊗ₜ u₃) ≫ α_ₜ f' g' h' ≅ α_ₜ f g h ≫ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) :=
  (associator (a := a) (b := b) (c := c) (d := d)).hom.naturality
    (a := (f, g, h)) (b := (f', g', h')) (u₁, u₂, u₃)

/-- Naturality of left unitor. -/
def lUnitNat {f f' : a ⟶ b} (u : f ⟶ f') : (𝟙 a ◁ₜ u) ≫ lUnit₂ f' ≅ lUnit₂ f ≫ u :=
  leftUnitor.hom.naturality u

/-- Naturality of inverse right unitor. -/
def rUnitInvNat {f f' : a ⟶ b} (u : f ⟶ f') :
    u ≫ rUnit₂Inv f' ≅ rUnit₂Inv f ≫ (u ▷ₜ 𝟙 b) :=
  rightUnitor.inv.naturality u

/-!
### Source and target 2-cells for modifications
-/

/-- Source of pentagonator. -/
abbrev pentSrc (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    ((f ≫ g) ≫ h) ≫ i ⟶ f ≫ (g ≫ (h ≫ i)) :=
  (α_ₜ f g h ▷ₜ i) ≫ α_ₜ f (g ≫ h) i ≫ (f ◁ₜ α_ₜ g h i)

/-- Target of pentagonator. -/
abbrev pentTgt (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    ((f ≫ g) ≫ h) ≫ i ⟶ f ≫ (g ≫ (h ≫ i)) :=
  α_ₜ (f ≫ g) h i ≫ α_ₜ f g (h ≫ i)

/-- Source of `μ`. -/
abbrev unitSrc (f : a ⟶ b) (g : b ⟶ c) : f ≫ g ⟶ f ≫ g :=
  (rUnit₂Inv f ▷ₜ g) ≫ α_ₜ f (𝟙 b) g ≫ (f ◁ₜ lUnit₂ g)

/-- Source of `λ`. -/
abbrev lUnitSrc (f : a ⟶ b) (g : b ⟶ c) : (𝟙 a ≫ f) ≫ g ⟶ f ≫ g := lUnit₂ f ▷ₜ g

/-- Target of `λ`. -/
abbrev lUnitTgt (f : a ⟶ b) (g : b ⟶ c) : (𝟙 a ≫ f) ≫ g ⟶ f ≫ g :=
  α_ₜ (𝟙 a) f g ≫ lUnit₂ (f ≫ g)

/-- Source of `ρ`. -/
abbrev rUnitSrc (f : a ⟶ b) (g : b ⟶ c) : f ≫ g ⟶ f ≫ (g ≫ 𝟙 c) := f ◁ₜ rUnit₂Inv g

/-- Target of `ρ`. -/
abbrev rUnitTgt (f : a ⟶ b) (g : b ⟶ c) : f ≫ g ⟶ f ≫ (g ≫ 𝟙 c) :=
  rUnit₂Inv (f ≫ g) ≫ α_ₜ f g (𝟙 c)

variable {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} {i i' : d ⟶ e}

/-- Naturality of pentagonator source. -/
def pentSrcNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    (((u₁ ⊗ₜ u₂) ⊗ₜ u₃) ⊗ₜ u₄) ≫ pentSrc f' g' h' i' ⟶
      pentSrc f g h i ≫ (u₁ ⊗ₜ (u₂ ⊗ₜ (u₃ ⊗ₜ u₄))) :=
  𝟙 _ ⊗≫
    (squareTensorRight (assocNat u₁ u₂ u₃) u₄).hom ▷
      (α_ₜ f' (g' ≫ h') i' ≫ (f' ◁ₜ α_ₜ g' h' i')) ⊗≫
    (α_ₜ f g h ▷ₜ i) ◁ ((assocNat u₁ (u₂ ⊗ₜ u₃) u₄).hom ▷ (f' ◁ₜ α_ₜ g' h' i')) ⊗≫
    ((α_ₜ f g h ▷ₜ i) ≫ α_ₜ f (g ≫ h) i) ◁
      (squareTensorLeft u₁ (assocNat u₂ u₃ u₄)).hom ⊗≫ 𝟙 _

/-- Naturality of pentagonator target. -/
def pentTgtNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    (((u₁ ⊗ₜ u₂) ⊗ₜ u₃) ⊗ₜ u₄) ≫ pentTgt f' g' h' i' ⟶
      pentTgt f g h i ≫ (u₁ ⊗ₜ (u₂ ⊗ₜ (u₃ ⊗ₜ u₄))) :=
  𝟙 _ ⊗≫ (assocNat (u₁ ⊗ₜ u₂) u₃ u₄).hom ▷ α_ₜ f' g' (h' ≫ i') ⊗≫
    α_ₜ (f ≫ g) h i ◁ (assocNat u₁ u₂ (u₃ ⊗ₜ u₄)).hom ⊗≫ 𝟙 _

/-- Naturality of `μ` source. -/
def unitSrcNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    (u₁ ⊗ₜ u₂) ≫ unitSrc f' g' ⟶ unitSrc f g ≫ (u₁ ⊗ₜ u₂) :=
  𝟙 _ ⊗≫
    (squareTensorRight (rUnitInvNat u₁) u₂).hom ▷
      (α_ₜ f' (𝟙 b) g' ≫ (f' ◁ₜ lUnit₂ g')) ⊗≫
    (rUnit₂Inv f ▷ₜ g) ◁ ((assocNat u₁ (𝟙 (𝟙 b)) u₂).hom ▷ (f' ◁ₜ lUnit₂ g')) ⊗≫
    ((rUnit₂Inv f ▷ₜ g) ≫ α_ₜ f (𝟙 b) g) ◁
      (squareTensorLeft u₁ (lUnitNat u₂)).hom ⊗≫ 𝟙 _

/-- Naturality of `μ` target, which is identity. -/
def unitTgtNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    (u₁ ⊗ₜ u₂) ≫ 𝟙 (f' ≫ g') ⟶ 𝟙 (f ≫ g) ≫ (u₁ ⊗ₜ u₂) :=
  (ρ_ (u₁ ⊗ₜ u₂)).hom ≫ (λ_ (u₁ ⊗ₜ u₂)).inv

/-- Naturality of `λ` source. -/
def lUnitSrcNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    ((𝟙 a ◁ₜ u₁) ⊗ₜ u₂) ≫ lUnitSrc f' g' ⟶ lUnitSrc f g ≫ (u₁ ⊗ₜ u₂) :=
  (squareTensorRight (lUnitNat u₁) u₂).hom

/-- Naturality of `λ` target. -/
def lUnitTgtNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    ((𝟙 a ◁ₜ u₁) ⊗ₜ u₂) ≫ lUnitTgt f' g' ⟶ lUnitTgt f g ≫ (u₁ ⊗ₜ u₂) :=
  𝟙 _ ⊗≫ (assocNat (𝟙 (𝟙 a)) u₁ u₂).hom ▷ lUnit₂ (f' ≫ g') ⊗≫
    α_ₜ (𝟙 a) f g ◁ (lUnitNat (u₁ ⊗ₜ u₂)).hom ⊗≫ 𝟙 _

/-- Naturality of `ρ` source. -/
def rUnitSrcNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    (u₁ ⊗ₜ u₂) ≫ rUnitSrc f' g' ⟶ rUnitSrc f g ≫ (u₁ ⊗ₜ (u₂ ▷ₜ 𝟙 c)) :=
  (squareTensorLeft u₁ (rUnitInvNat u₂)).hom

/-- Naturality of `ρ` target. -/
def rUnitTgtNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    (u₁ ⊗ₜ u₂) ≫ rUnitTgt f' g' ⟶ rUnitTgt f g ≫ (u₁ ⊗ₜ (u₂ ▷ₜ 𝟙 c)) :=
  𝟙 _ ⊗≫ (rUnitInvNat (u₁ ⊗ₜ u₂)).hom ▷ α_ₜ f' g' (𝟙 c) ⊗≫
    rUnit₂Inv (f ≫ g) ◁ (assocNat u₁ u₂ (𝟙 (𝟙 c))).hom ⊗≫ 𝟙 _

end Modifications

end TricategoryData

/-!
## Tricategories
-/

open TricategoryStruct TricategoryData

set_option linter.checkUnivs false in
/-- Tricategory data with invertible modifications `π`, `μ`, `λ`, `ρ`. -/
class TricategoryCells (B : Type u) extends TricategoryData.{x, w, v} B where
  /-- Pentagonator `π`. -/
  pentagonator {a b c d e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
      pentSrc f g h i ≅ pentTgt f g h i
  /-- `π` is a modification. -/
  pentagonator_naturality {a b c d e : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
      {i i' : d ⟶ e} (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
      (((u₁ ⊗ₜ u₂) ⊗ₜ u₃) ⊗ₜ u₄) ◁ (pentagonator f' g' h' i').hom ≫ pentTgtNat u₁ u₂ u₃ u₄ =
        pentSrcNat u₁ u₂ u₃ u₄ ≫ (pentagonator f g h i).hom ▷ (u₁ ⊗ₜ (u₂ ⊗ₜ (u₃ ⊗ₜ u₄)))
  /-- Unitor `μ`. -/
  unitor {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : unitSrc f g ≅ 𝟙 (f ≫ g)
  /-- `μ` is a modification. -/
  unitor_naturality {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
      (u₁ ⊗ₜ u₂) ◁ (unitor f' g').hom ≫ unitTgtNat u₁ u₂ =
        unitSrcNat u₁ u₂ ≫ (unitor f g).hom ▷ (u₁ ⊗ₜ u₂)
  /-- Left unitor comparison `λ`. -/
  leftUnitorComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : lUnitSrc f g ≅ lUnitTgt f g
  /-- `λ` is a modification. -/
  leftUnitorComp_naturality {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
      (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
      ((𝟙 a ◁ₜ u₁) ⊗ₜ u₂) ◁ (leftUnitorComp f' g').hom ≫ lUnitTgtNat u₁ u₂ =
        lUnitSrcNat u₁ u₂ ≫ (leftUnitorComp f g).hom ▷ (u₁ ⊗ₜ u₂)
  /-- Right unitor comparison `ρ`. -/
  rightUnitorComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : rUnitSrc f g ≅ rUnitTgt f g
  /-- `ρ` is a modification. -/
  rightUnitorComp_naturality {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
      (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
      (u₁ ⊗ₜ u₂) ◁ (rightUnitorComp f' g').hom ≫ rUnitTgtNat u₁ u₂ =
        rUnitSrcNat u₁ u₂ ≫ (rightUnitorComp f g).hom ▷ (u₁ ⊗ₜ (u₂ ▷ₜ 𝟙 c))

namespace TricategoryCells

open TricategoryStruct TricategoryData

variable {B : Type u} [TricategoryCells.{x, w, v, u} B]

section Whisker

variable {a b c : B}

/-- Whiskering invertible 3-cell on left. -/
def whiskerLeftIso₃ (f : a ⟶ b) {g h : b ⟶ c} {η θ : g ⟶ h} (Γ : η ≅ θ) : f ◁ₜ η ≅ f ◁ₜ θ :=
  comp'.map₂Iso ((Iso.refl (𝟙 f)).prod Γ)

/-- Whiskering invertible 3-cell on right. -/
def whiskerRightIso₃ {f g : a ⟶ b} {η θ : f ⟶ g} (Γ : η ≅ θ) (h : b ⟶ c) : η ▷ₜ h ≅ θ ▷ₜ h :=
  comp'.map₂Iso (Γ.prod (Iso.refl (𝟙 h)))

/-- Compatibility name for the structural threefold left compositor at native Cells. -/
def whiskerLeftComp₃ (f : a ⟶ b) {g h k l : b ⟶ c} (u : g ⟶ h) (v : h ⟶ k) (w : k ⟶ l) :
    f ◁ₜ (u ≫ v ≫ w) ≅ (f ◁ₜ u) ≫ (f ◁ₜ v) ≫ (f ◁ₜ w) :=
  TricategoryStruct.whiskerLeftComp₃ f u v w

/-- Compatibility name for the structural threefold right compositor at native Cells. -/
def whiskerRightComp₃ {f g k l : a ⟶ b} (u : f ⟶ g) (v : g ⟶ k) (w : k ⟶ l) (h : b ⟶ c) :
    (u ≫ v ≫ w) ▷ₜ h ≅ (u ▷ₜ h) ≫ (v ▷ₜ h) ≫ (w ▷ₜ h) :=
  TricategoryStruct.whiskerRightComp₃ u v w h

/-- The full original value of the native threefold left compositor. -/
theorem whiskerLeftComp₃_eq (f : a ⟶ b) {g h k l : b ⟶ c}
    (u : g ⟶ h) (v : h ⟶ k) (w : k ⟶ l) :
    whiskerLeftComp₃ f u v w =
      whiskerLeftComp f u (v ≫ w) ≪≫ whiskerLeftIso _ (whiskerLeftComp f v w) := rfl

/-- The full original value of the native threefold right compositor. -/
theorem whiskerRightComp₃_eq {f g k l : a ⟶ b}
    (u : f ⟶ g) (v : g ⟶ k) (w : k ⟶ l) (h : b ⟶ c) :
    whiskerRightComp₃ u v w h =
      whiskerRightComp u (v ≫ w) h ≪≫ whiskerLeftIso _ (whiskerRightComp v w h) := rfl

end Whisker

section K5

variable {a b c d e z : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z)

/-- Six-step path around `K₅`. -/
abbrev k5Src : (((f ≫ g) ≫ h) ≫ i) ≫ j ⟶ f ≫ (g ≫ (h ≫ (i ≫ j))) :=
  ((α_ₜ f g h ▷ₜ i) ▷ₜ j) ≫ (α_ₜ f (g ≫ h) i ▷ₜ j) ≫ ((f ◁ₜ α_ₜ g h i) ▷ₜ j) ≫
    α_ₜ f (g ≫ (h ≫ i)) j ≫ (f ◁ₜ α_ₜ g (h ≫ i) j) ≫ (f ◁ₜ (g ◁ₜ α_ₜ h i j))

/-- Three-step path around `K₅`. -/
abbrev k5Tgt : (((f ≫ g) ≫ h) ≫ i) ≫ j ⟶ f ≫ (g ≫ (h ≫ (i ≫ j))) :=
  α_ₜ ((f ≫ g) ≫ h) i j ≫ α_ₜ (f ≫ g) h (i ≫ j) ≫ α_ₜ f g (h ≫ (i ≫ j))

/-- Pentagonator whiskered on left with constraints. -/
def pentagonatorWhiskerLeft :
    (f ◁ₜ (α_ₜ g h i ▷ₜ j)) ≫ (f ◁ₜ α_ₜ g (h ≫ i) j) ≫ (f ◁ₜ (g ◁ₜ α_ₜ h i j)) ≅
      (f ◁ₜ α_ₜ (g ≫ h) i j) ≫ (f ◁ₜ α_ₜ g h (i ≫ j)) :=
  (TricategoryStruct.whiskerLeftComp₃ f _ _ _).symm ≪≫ whiskerLeftIso₃ f (pentagonator g h i j) ≪≫
    whiskerLeftComp f _ _

/-- Pentagonator whiskered on right. -/
def pentagonatorWhiskerRight :
    ((α_ₜ f g h ▷ₜ i) ▷ₜ j) ≫ (α_ₜ f (g ≫ h) i ▷ₜ j) ≫ ((f ◁ₜ α_ₜ g h i) ▷ₜ j) ≅
      (α_ₜ (f ≫ g) h i ▷ₜ j) ≫ (α_ₜ f g (h ≫ i) ▷ₜ j) :=
  (TricategoryStruct.whiskerRightComp₃ _ _ _ j).symm ≪≫
    whiskerRightIso₃ (pentagonator f g h i) j ≪≫
    whiskerRightComp _ _ j

/-- Left pasting of `K₅` axiom. -/
def k5Left : k5Src f g h i j ⟶ k5Tgt f g h i j :=
  𝟙 _ ⊗≫
    ((((α_ₜ f g h ▷ₜ i) ▷ₜ j) ≫ (α_ₜ f (g ≫ h) i ▷ₜ j))) ◁
      ((assocNatM f (α_ₜ g h i) j).hom ▷
        ((f ◁ₜ α_ₜ g (h ≫ i) j) ≫ (f ◁ₜ (g ◁ₜ α_ₜ h i j)))) ⊗≫
    (((α_ₜ f g h ▷ₜ i) ▷ₜ j) ≫ (α_ₜ f (g ≫ h) i ▷ₜ j) ≫ α_ₜ f ((g ≫ h) ≫ i) j) ◁
      (pentagonatorWhiskerLeft f g h i j).hom ⊗≫
    ((α_ₜ f g h ▷ₜ i) ▷ₜ j) ◁
      ((pentagonator f (g ≫ h) i j).hom ▷ (f ◁ₜ α_ₜ g h (i ≫ j))) ⊗≫
    (assocNatL (α_ₜ f g h) i j).hom ▷
      (α_ₜ f (g ≫ h) (i ≫ j) ≫ (f ◁ₜ α_ₜ g h (i ≫ j))) ⊗≫
    α_ₜ ((f ≫ g) ≫ h) i j ◁ (pentagonator f g h (i ≫ j)).hom ⊗≫ 𝟙 _

/-- Right pasting of `K₅` axiom. -/
def k5Right : k5Src f g h i j ⟶ k5Tgt f g h i j :=
  𝟙 _ ⊗≫
    (pentagonatorWhiskerRight f g h i j).hom ▷
      (α_ₜ f (g ≫ (h ≫ i)) j ≫ (f ◁ₜ α_ₜ g (h ≫ i) j) ≫ (f ◁ₜ (g ◁ₜ α_ₜ h i j))) ⊗≫
    (α_ₜ (f ≫ g) h i ▷ₜ j) ◁
      ((pentagonator f g (h ≫ i) j).hom ▷ (f ◁ₜ (g ◁ₜ α_ₜ h i j))) ⊗≫
    ((α_ₜ (f ≫ g) h i ▷ₜ j) ≫ α_ₜ (f ≫ g) (h ≫ i) j) ◁
      (assocNatR f g (α_ₜ h i j)).inv ⊗≫
    (pentagonator (f ≫ g) h i j).hom ▷ α_ₜ f g (h ≫ (i ≫ j)) ⊗≫ 𝟙 _

end K5

section Units

variable {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)

/-- `μ` whiskered on right. -/
def unitorWhiskerRight :
    ((rUnit₂Inv f ▷ₜ g) ▷ₜ h) ≫ (α_ₜ f (𝟙 b) g ▷ₜ h) ≫ ((f ◁ₜ lUnit₂ g) ▷ₜ h) ≅
      𝟙 ((f ≫ g) ≫ h) :=
  (TricategoryStruct.whiskerRightComp₃ _ _ _ h).symm ≪≫ whiskerRightIso₃ (unitor f g) h ≪≫
    whiskerRightId (f ≫ g) h

/-- `μ` whiskered on left. -/
def unitorWhiskerLeft :
    (f ◁ₜ (rUnit₂Inv g ▷ₜ h)) ≫ (f ◁ₜ α_ₜ g (𝟙 c) h) ≫ (f ◁ₜ (g ◁ₜ lUnit₂ h)) ≅
      𝟙 (f ≫ (g ≫ h)) :=
  (TricategoryStruct.whiskerLeftComp₃ f _ _ _).symm ≪≫
    whiskerLeftIso₃ f (unitor g h) ≪≫ whiskerLeftId f (g ≫ h)

/-- `λ` whiskered on left. -/
def leftUnitorCompWhiskerLeft :
    f ◁ₜ (lUnit₂ g ▷ₜ h) ≅ (f ◁ₜ α_ₜ (𝟙 b) g h) ≫ (f ◁ₜ lUnit₂ (g ≫ h)) :=
  whiskerLeftIso₃ f (leftUnitorComp g h) ≪≫ whiskerLeftComp f _ _

/-- `ρ` whiskered on right. -/
def rightUnitorCompWhiskerRight :
    (f ◁ₜ rUnit₂Inv g) ▷ₜ h ≅ (rUnit₂Inv (f ≫ g) ▷ₜ h) ≫ (α_ₜ f g (𝟙 c) ▷ₜ h) :=
  whiskerRightIso₃ (rightUnitorComp f g) h ≪≫ whiskerRightComp _ _ h

/-- Source for second unit axiom. -/
abbrev unit₂Src : (f ≫ g) ≫ h ⟶ f ≫ (g ≫ h) :=
  ((rUnit₂Inv f ▷ₜ g) ▷ₜ h) ≫ (α_ₜ f (𝟙 b) g ▷ₜ h) ≫ ((f ◁ₜ lUnit₂ g) ▷ₜ h) ≫ α_ₜ f g h

/-- Left pasting of second unit axiom. -/
def unit₂Left : unit₂Src f g h ⟶ α_ₜ f g h :=
  𝟙 _ ⊗≫
    (((rUnit₂Inv f ▷ₜ g) ▷ₜ h) ≫ (α_ₜ f (𝟙 b) g ▷ₜ h)) ◁
      (assocNatM f (lUnit₂ g) h).hom ⊗≫
    (((rUnit₂Inv f ▷ₜ g) ▷ₜ h) ≫ (α_ₜ f (𝟙 b) g ▷ₜ h) ≫ α_ₜ f (𝟙 b ≫ g) h) ◁
      (leftUnitorCompWhiskerLeft f g h).hom ⊗≫
    ((rUnit₂Inv f ▷ₜ g) ▷ₜ h) ◁
      ((pentagonator f (𝟙 b) g h).hom ▷ (f ◁ₜ lUnit₂ (g ≫ h))) ⊗≫
    (assocNatL (rUnit₂Inv f) g h).hom ▷
      (α_ₜ f (𝟙 b) (g ≫ h) ≫ (f ◁ₜ lUnit₂ (g ≫ h))) ⊗≫
    α_ₜ f g h ◁ (unitor f (g ≫ h)).hom ⊗≫ 𝟙 _

/-- Right pasting of second unit axiom. -/
def unit₂Right : unit₂Src f g h ⟶ α_ₜ f g h :=
  𝟙 _ ⊗≫ (unitorWhiskerRight f g h).hom ▷ α_ₜ f g h ⊗≫ 𝟙 _

/-- Source for third unit axiom. -/
abbrev unit₃Src : (f ≫ g) ≫ h ⟶ f ≫ (g ≫ h) :=
  α_ₜ f g h ≫ (f ◁ₜ (rUnit₂Inv g ▷ₜ h)) ≫ (f ◁ₜ α_ₜ g (𝟙 c) h) ≫ (f ◁ₜ (g ◁ₜ lUnit₂ h))

/-- Left pasting of third unit axiom. -/
def unit₃Left : unit₃Src f g h ⟶ α_ₜ f g h :=
  𝟙 _ ⊗≫
    (assocNatM f (rUnit₂Inv g) h).inv ▷
      ((f ◁ₜ α_ₜ g (𝟙 c) h) ≫ (f ◁ₜ (g ◁ₜ lUnit₂ h))) ⊗≫
    (rightUnitorCompWhiskerRight f g h).hom ▷
      (α_ₜ f (g ≫ 𝟙 c) h ≫ (f ◁ₜ α_ₜ g (𝟙 c) h) ≫ (f ◁ₜ (g ◁ₜ lUnit₂ h))) ⊗≫
    (rUnit₂Inv (f ≫ g) ▷ₜ h) ◁
      ((pentagonator f g (𝟙 c) h).hom ▷ (f ◁ₜ (g ◁ₜ lUnit₂ h))) ⊗≫
    ((rUnit₂Inv (f ≫ g) ▷ₜ h) ≫ α_ₜ (f ≫ g) (𝟙 c) h) ◁
      (assocNatR f g (lUnit₂ h)).inv ⊗≫
    (unitor (f ≫ g) h).hom ▷ α_ₜ f g h ⊗≫ 𝟙 _

/-- Right pasting of third unit axiom. -/
def unit₃Right : unit₃Src f g h ⟶ α_ₜ f g h :=
  𝟙 _ ⊗≫ α_ₜ f g h ◁ (unitorWhiskerLeft f g h).hom ⊗≫ 𝟙 _

end Units

end TricategoryCells

open TricategoryStruct TricategoryData TricategoryCells

set_option linter.checkUnivs false in
/-- An algebraic tricategory after Gurski Definition 3.1.2, with three axioms. -/
class Tricategory (B : Type u) extends TricategoryCells.{x, w, v} B where
  /-- Nonabelian 4-cocycle condition `K₅`. -/
  k5 {a b c d e z : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
      k5Left f g h i j = k5Right f g h i j
  /-- Second unit axiom. -/
  unit_left {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
      unit₂Left f g h = unit₂Right f g h
  /-- Third unit axiom. -/
  unit_right {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
      unit₃Left f g h = unit₃Right f g h

end CategoryTheory
