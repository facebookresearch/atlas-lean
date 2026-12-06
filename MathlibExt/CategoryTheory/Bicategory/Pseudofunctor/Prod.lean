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

public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Product pseudofunctors

This module provides product operations for pseudofunctors:

* `Pseudofunctor.prodMap` – the product of two pseudofunctors
  `F × G : A × A' ⥤ᵖ B × B'`.
* `Pseudofunctor.StrongTrans.prod` – product of strong transformations.
* `Pseudofunctor.unassoc` – strict reassociation
  `A × (A' × B) ⥤ᵖ (A × A') × B`.
* `Bicategory.Prod.rev₃` – reversal of a triple product
  `X × Y × Z ⥤ Z × Y × X`.
* Component lemmas for identity pseudofunctors, product 2-cells,
  and the uniform-universe product instance.

The product bicategory has two definitionally equal instances,
`Bicategory.prod` (with `@[simps!]`) and `Bicategory.uniformProd`
(without its own `simps`).  Lemmas are therefore restated for both paths
when needed, so that rewriting works regardless of which instance typeclass
resolution picks. The `uniformProd_*` simp lemmas below are explicitly retained
for future tricategory/product normal forms: they provide the canonical simp
normal-form API for uniform-universe products even though the current
bicategory build does not strictly require them.

-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
variable {A' : Type u₂} [Bicategory.{w₂, v₂} A']
variable {B : Type u₃} [Bicategory.{w₃, v₃} B]
variable {B' : Type u₄} [Bicategory.{w₄, v₄} B']

/-- The product of two pseudofunctors `F × G : A × A' ⥤ᵖ B × B'`. -/
@[simps]
def prodMap (F : A ⥤ᵖ B) (G : A' ⥤ᵖ B') : A × A' ⥤ᵖ B × B' where
  obj a := (F.obj a.1, G.obj a.2)
  map f := (F.map f.1, G.map f.2)
  map₂ η := (F.map₂ η.1, G.map₂ η.2)
  map₂_id _ := by
    apply Prod.ext <;> simp
  map₂_comp _ _ := by
    apply Prod.ext <;> simp
  mapId a := Iso.prod (F.mapId a.1) (G.mapId a.2)
  mapComp f g := Iso.prod (F.mapComp f.1 g.1) (G.mapComp f.2 g.2)
  map₂_whisker_left := by
    intros
    apply Prod.ext <;> simp
  map₂_whisker_right := by
    intros
    apply Prod.ext <;> simp
  map₂_associator := by
    intros
    apply Prod.ext <;> simp
  map₂_left_unitor := by
    intros
    apply Prod.ext <;> simp
  map₂_right_unitor := by
    intros
    apply Prod.ext <;> simp

@[simp]
lemma prodMap_obj (F : A ⥤ᵖ B) (G : A' ⥤ᵖ B') (a : A × A') :
    (prodMap F G).obj a = (F.obj a.1, G.obj a.2) :=
  rfl

@[simp]
lemma prodMap_map (F : A ⥤ᵖ B) (G : A' ⥤ᵖ B')
    {x y : A × A'} (f : x ⟶ y) :
    (prodMap F G).map f = (F.map f.1, G.map f.2) :=
  rfl

@[simp]
lemma prodMap_map₂ (F : A ⥤ᵖ B) (G : A' ⥤ᵖ B')
    {x y : A × A'} {f g : x ⟶ y} (η : f ⟶ g) :
    (prodMap F G).map₂ η = (F.map₂ η.1, G.map₂ η.2) :=
  rfl

@[simp]
lemma prodMap_mapComp_hom (F : A ⥤ᵖ B) (G : A' ⥤ᵖ B')
    {x y z : A × A'} (f : x ⟶ y) (g : y ⟶ z) :
    ((prodMap F G).mapComp f g).hom = ((F.mapComp f.1 g.1).hom, (G.mapComp f.2 g.2).hom) :=
  rfl

@[simp]
lemma prodMap_mapComp_inv (F : A ⥤ᵖ B) (G : A' ⥤ᵖ B')
    {x y z : A × A'} (f : x ⟶ y) (g : y ⟶ z) :
    ((prodMap F G).mapComp f g).inv = ((F.mapComp f.1 g.1).inv, (G.mapComp f.2 g.2).inv) :=
  rfl

@[simp]
lemma prodMap_mapId_hom (F : A ⥤ᵖ B) (G : A' ⥤ᵖ B') (a : A × A') :
    ((prodMap F G).mapId a).hom = ((F.mapId a.1).hom, (G.mapId a.2).hom) :=
  rfl

@[simp]
lemma prodMap_mapId_inv (F : A ⥤ᵖ B) (G : A' ⥤ᵖ B') (a : A × A') :
    ((prodMap F G).mapId a).inv = ((F.mapId a.1).inv, (G.mapId a.2).inv) :=
  rfl

section Reassoc

variable {A₁ : Type u₁} {A₂ : Type u₂} {B₁ : Type u₃}
  [Bicategory A₁] [Bicategory A₂] [Bicategory B₁]

/-- Reassociation `A × (A' × B) ⥤ᵖ (A × A') × B`, strict but viewed as a pseudofunctor. -/
@[simps]
def unassoc (A : Type u₁) (A' : Type u₂) (B : Type u₃)
    [Bicategory A] [Bicategory A'] [Bicategory B] :
    A × (A' × B) ⥤ᵖ (A × A') × B where
  obj a := ((a.1, a.2.1), a.2.2)
  map f := ((f.1, f.2.1), f.2.2)
  map₂ η := ((η.1, η.2.1), η.2.2)
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by
    intros
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp
  map₂_whisker_right := by
    intros
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp
  map₂_associator := by
    intros
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp
  map₂_left_unitor := by
    intros
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp
  map₂_right_unitor := by
    intros
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp

@[simp]
lemma unassoc_obj' (A : Type u₁) (A' : Type u₂) (B : Type u₃)
    [Bicategory A] [Bicategory A'] [Bicategory B]
    (a : A × A' × B) :
    (unassoc A A' B).obj a = ((a.1, a.2.1), a.2.2) :=
  rfl

@[simp]
lemma unassoc_mapId_hom' (A : Type u₁) (A' : Type u₂) (B : Type u₃)
    [Bicategory A] [Bicategory A'] [Bicategory B]
    (a : A × A' × B) :
    ((unassoc A A' B).mapId a).hom = 𝟙 _ :=
  rfl

@[simp]
lemma unassoc_mapId_inv' (A : Type u₁) (A' : Type u₂) (B : Type u₃)
    [Bicategory A] [Bicategory A'] [Bicategory B]
    (a : A × A' × B) :
    ((unassoc A A' B).mapId a).inv = 𝟙 _ :=
  rfl

/-- Simp-friendly aliases matching the reference naming. -/
@[simp] lemma unassoc_map_component {A : Type u₁} {A' : Type u₂} {B : Type u₃}
    [Bicategory A] [Bicategory A'] [Bicategory B]
    {x y : A × A' × B} (f : x ⟶ y) :
    (unassoc A A' B).map f = ((f.1, f.2.1), f.2.2) := rfl

@[simp] lemma unassoc_map₂_component {A : Type u₁} {A' : Type u₂} {B : Type u₃}
    [Bicategory A] [Bicategory A'] [Bicategory B]
    {x y : A × A' × B} {f g : x ⟶ y} (η : f ⟶ g) :
    (unassoc A A' B).map₂ η = ((η.1, η.2.1), η.2.2) := rfl

@[simp] lemma unassoc_mapComp_hom_component {A : Type u₁} {A' : Type u₂} {B : Type u₃}
    [Bicategory A] [Bicategory A'] [Bicategory B]
    {x y z : A × A' × B} (f : x ⟶ y) (g : y ⟶ z) :
    ((unassoc A A' B).mapComp f g).hom = 𝟙 _ := rfl

@[simp] lemma unassoc_mapComp_inv_component {A : Type u₁} {A' : Type u₂} {B : Type u₃}
    [Bicategory A] [Bicategory A'] [Bicategory B]
    {x y z : A × A' × B} (f : x ⟶ y) (g : y ⟶ z) :
    ((unassoc A A' B).mapComp f g).inv = 𝟙 _ := rfl

end Reassoc

@[simp]
lemma id_map {x y : A} (f : x ⟶ y) :
    (Pseudofunctor.id A).map f = f :=
  rfl

@[simp]
lemma id_map₂ {x y : A} {f g : x ⟶ y} (η : f ⟶ g) :
    (Pseudofunctor.id A).map₂ η = η :=
  rfl

@[simp]
lemma id_mapComp_hom {x y z : A} (f : x ⟶ y) (g : y ⟶ z) :
    ((Pseudofunctor.id A).mapComp f g).hom = 𝟙 _ :=
  rfl

@[simp]
lemma id_mapComp_inv {x y z : A} (f : x ⟶ y) (g : y ⟶ z) :
    ((Pseudofunctor.id A).mapComp f g).inv = 𝟙 _ :=
  rfl

@[simp]
lemma id_mapId_hom (a : A) :
    ((Pseudofunctor.id A).mapId a).hom = 𝟙 _ :=
  rfl

@[simp]
lemma id_mapId_inv (a : A) :
    ((Pseudofunctor.id A).mapId a).inv = 𝟙 _ :=
  rfl

/-- A pair of identity 2-cells is the identity 2-cell in the product bicategory. -/
@[simp]
lemma prod_mk_id₂ {x y : A × A'} (f : x ⟶ y) :
    ((𝟙 f.1, 𝟙 f.2) : f ⟶ f) = 𝟙 f :=
  rfl

/-- First projection of an identity 2-cell in the product bicategory. -/
@[simp]
lemma prod_id₂_fst {x y : A × A'} (f : x ⟶ y) :
    (𝟙 f : f ⟶ f).1 = 𝟙 f.1 :=
  rfl

/-- Second projection of an identity 2-cell in the product bicategory. -/
@[simp]
lemma prod_id₂_snd {x y : A × A'} (f : x ⟶ y) :
    (𝟙 f : f ⟶ f).2 = 𝟙 f.2 :=
  rfl

section UniformProd

universe wU vU uU

variable {P Q : Type uU} [Bicategory.{wU, vU} P] [Bicategory.{wU, vU} Q]

/-- Uniform-universe variant: a pair of identity 2-cells is the identity 2-cell.

These uniformProd lemmas are retained as simp normal-form APIs for
future tricategory/product coherence; the current bicategory build survives
their removal but downstream tricategory normal forms may need them. -/
@[simp]
lemma uniformProd_mk_id₂ {x y : P × Q} (f : x ⟶ y) :
    ((𝟙 f.1, 𝟙 f.2) : f ⟶ f) = 𝟙 f :=
  rfl

@[simp]
lemma uniformProd_id₂_fst {x y : P × Q} (f : x ⟶ y) :
    (𝟙 f : f ⟶ f).1 = 𝟙 f.1 :=
  rfl

@[simp]
lemma uniformProd_id₂_snd {x y : P × Q} (f : x ⟶ y) :
    (𝟙 f : f ⟶ f).2 = 𝟙 f.2 :=
  rfl

end UniformProd

end Pseudofunctor

namespace Pseudofunctor.StrongTrans

open scoped Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {A' : Type u₂} [Bicategory.{w₂, v₂} A']
variable {B : Type u₃} [Bicategory.{w₃, v₃} B] {B' : Type u₄} [Bicategory.{w₄, v₄} B']
variable {F F' : A ⥤ᵖ B} {G G' : A' ⥤ᵖ B'}

/-- Product of strong transformations `η × θ : F.prodMap G ⟶ F'.prodMap G'`. -/
@[simps]
def prod (η : F ⟶ F') (θ : G ⟶ G') :
    Pseudofunctor.prodMap F G ⟶ Pseudofunctor.prodMap F' G' where
  app a := (η.app a.1, θ.app a.2)
  naturality f := (η.naturality f.1).prod (θ.naturality f.2)
  naturality_naturality _ := by
    refine Prod.ext ?_ ?_
    exacts [η.naturality_naturality _, θ.naturality_naturality _]
  naturality_id _ := by
    refine Prod.ext ?_ ?_
    exacts [η.naturality_id _, θ.naturality_id _]
  naturality_comp _ _ := by
    refine Prod.ext ?_ ?_
    exacts [η.naturality_comp _ _, θ.naturality_comp _ _]

/-- Product of identities is identity. -/
@[simp] theorem prod_id : prod (𝟙 F) (𝟙 G) = 𝟙 (Pseudofunctor.prodMap F G) := rfl

/-- Products distribute over vertical composition. -/
@[simp] theorem prod_vcomp {F'' : A ⥤ᵖ B} {G'' : A' ⥤ᵖ B'}
    (η : F ⟶ F') (η' : F' ⟶ F'') (θ : G ⟶ G') (θ' : G' ⟶ G'') :
    prod (η ≫ η') (θ ≫ θ') = prod η θ ≫ prod η' θ' := rfl

end Pseudofunctor.StrongTrans

namespace Bicategory.Prod

section GenericProd

universe wGP₁ vGP₁ uGP₁ wGP₂ vGP₂ uGP₂

variable {P : Type uGP₁} [Bicategory.{wGP₁, vGP₁} P] {Q : Type uGP₂} [Bicategory.{wGP₂, vGP₂} Q]

@[simp] lemma comp_fst {x y z : P × Q} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

@[simp] lemma comp_snd {x y z : P × Q} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).2 = f.2 ≫ g.2 := rfl

@[simp] lemma id_eq (x : P × Q) : 𝟙 x = (𝟙 x.1, 𝟙 x.2) := rfl

@[simp] lemma whiskerLeft_fst {x y z : P × Q} (f : x ⟶ y) {g h : y ⟶ z}
    (η : g ⟶ h) : (f ◁ η).1 = f.1 ◁ η.1 := rfl

@[simp] lemma whiskerLeft_snd {x y z : P × Q} (f : x ⟶ y) {g h : y ⟶ z}
    (η : g ⟶ h) : (f ◁ η).2 = f.2 ◁ η.2 := rfl

@[simp] lemma whiskerRight_fst {x y z : P × Q} {f g : x ⟶ y}
    (η : f ⟶ g) (h : y ⟶ z) : (η ▷ h).1 = η.1 ▷ h.1 := rfl

@[simp] lemma whiskerRight_snd {x y z : P × Q} {f g : x ⟶ y}
    (η : f ⟶ g) (h : y ⟶ z) : (η ▷ h).2 = η.2 ▷ h.2 := rfl

@[simp] lemma vcomp_fst {x y : P × Q} {f g h : x ⟶ y}
    (η : f ⟶ g) (θ : g ⟶ h) : (η ≫ θ).1 = η.1 ≫ θ.1 := rfl

@[simp] lemma vcomp_snd {x y : P × Q} {f g h : x ⟶ y}
    (η : f ⟶ g) (θ : g ⟶ h) : (η ≫ θ).2 = η.2 ≫ θ.2 := rfl

@[simp] lemma associator_hom_fst {w x y z : P × Q} (f : w ⟶ x) (g : x ⟶ y)
    (h : y ⟶ z) : (α_ f g h).hom.1 = (α_ f.1 g.1 h.1).hom := rfl

@[simp] lemma associator_hom_snd {w x y z : P × Q} (f : w ⟶ x) (g : x ⟶ y)
    (h : y ⟶ z) : (α_ f g h).hom.2 = (α_ f.2 g.2 h.2).hom := rfl

@[simp] lemma associator_inv_fst {w x y z : P × Q} (f : w ⟶ x) (g : x ⟶ y)
    (h : y ⟶ z) : (α_ f g h).inv.1 = (α_ f.1 g.1 h.1).inv := rfl

@[simp] lemma associator_inv_snd {w x y z : P × Q} (f : w ⟶ x) (g : x ⟶ y)
    (h : y ⟶ z) : (α_ f g h).inv.2 = (α_ f.2 g.2 h.2).inv := rfl

@[simp] lemma leftUnitor_hom_fst {x y : P × Q} (f : x ⟶ y) :
    (λ_ f).hom.1 = (λ_ f.1).hom := rfl

@[simp] lemma leftUnitor_hom_snd {x y : P × Q} (f : x ⟶ y) :
    (λ_ f).hom.2 = (λ_ f.2).hom := rfl

@[simp] lemma rightUnitor_hom_fst {x y : P × Q} (f : x ⟶ y) :
    (ρ_ f).hom.1 = (ρ_ f.1).hom := rfl

@[simp] lemma rightUnitor_hom_snd {x y : P × Q} (f : x ⟶ y) :
    (ρ_ f).hom.2 = (ρ_ f.2).hom := rfl

end GenericProd

universe wR vR uR

variable (X Y Z : Type uR) [Bicategory.{wR, vR} X] [Bicategory.{wR, vR} Y]
  [Bicategory.{wR, vR} Z]

/-- Reversal of a triple product `X × Y × Z ⥤ Z × Y × X`, as a strict pseudofunctor.
This matches the symmetry needed for opposite tricategories. -/
@[simps!]
def rev₃ : StrictPseudofunctor (X × Y × Z) (Z × Y × X) :=
  .mk'
    { obj T := (T.2.2, T.2.1, T.1)
      map f := (f.2.2, f.2.1, f.1)
      map₂ η := (η.2.2, η.2.1, η.1) }

section UniformProd

universe wU' vU' uU'

variable {P Q : Type uU'} [Bicategory.{wU', vU'} P] [Bicategory.{wU', vU'} Q]

/-- First component of composition in the uniform product bicategory.

Retained as simp normal-form for future tricategory/product work; uniform
instances have no `simps!` so these projections must stay explicit. -/
@[simp]
lemma uniformProd_comp_fst {x y z : P × Q} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).1 = f.1 ≫ g.1 :=
  rfl

/-- Second component of composition in the uniform product bicategory. -/
@[simp]
lemma uniformProd_comp_snd {x y z : P × Q} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).2 = f.2 ≫ g.2 :=
  rfl

/-- Identity 1-cell in the uniform product bicategory is componentwise identities. -/
@[simp]
lemma uniformProd_id_eq (x : P × Q) : 𝟙 x = (𝟙 x.1, 𝟙 x.2) :=
  rfl

/-- First component of left whiskering in the uniform product bicategory. -/
@[simp]
lemma uniformProd_whiskerLeft_fst {x y z : P × Q} (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    (f ◁ η).1 = f.1 ◁ η.1 :=
  rfl

/-- Second component of left whiskering in the uniform product bicategory. -/
@[simp]
lemma uniformProd_whiskerLeft_snd {x y z : P × Q} (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    (f ◁ η).2 = f.2 ◁ η.2 :=
  rfl

/-- First component of right whiskering in the uniform product bicategory. -/
@[simp]
lemma uniformProd_whiskerRight_fst {x y z : P × Q} {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    (η ▷ h).1 = η.1 ▷ h.1 :=
  rfl

/-- Second component of right whiskering in the uniform product bicategory. -/
@[simp]
lemma uniformProd_whiskerRight_snd {x y z : P × Q} {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    (η ▷ h).2 = η.2 ▷ h.2 :=
  rfl

/-- First component of vertical composition in the uniform product bicategory. -/
@[simp]
lemma uniformProd_vcomp_fst {x y : P × Q} {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).1 = η.1 ≫ θ.1 :=
  rfl

/-- Second component of vertical composition in the uniform product bicategory. -/
@[simp]
lemma uniformProd_vcomp_snd {x y : P × Q} {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).2 = η.2 ≫ θ.2 :=
  rfl

/-- First component of the associator's forward 2-cell in the uniform product bicategory. -/
@[simp]
lemma uniformProd_associator_hom_fst {w x y z : P × Q} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    (α_ f g h).hom.1 = (α_ f.1 g.1 h.1).hom :=
  rfl

/-- Second component of the associator's forward 2-cell in the uniform product bicategory. -/
@[simp]
lemma uniformProd_associator_hom_snd {w x y z : P × Q} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    (α_ f g h).hom.2 = (α_ f.2 g.2 h.2).hom :=
  rfl

/-- First component of the associator's inverse 2-cell in the uniform product bicategory. -/
@[simp]
lemma uniformProd_associator_inv_fst {w x y z : P × Q} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    (α_ f g h).inv.1 = (α_ f.1 g.1 h.1).inv :=
  rfl

/-- Second component of the associator's inverse 2-cell in the uniform product bicategory. -/
@[simp]
lemma uniformProd_associator_inv_snd {w x y z : P × Q} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    (α_ f g h).inv.2 = (α_ f.2 g.2 h.2).inv :=
  rfl

/-- First component of the left unitor's forward 2-cell in the uniform product bicategory. -/
@[simp]
lemma uniformProd_leftUnitor_hom_fst {x y : P × Q} (f : x ⟶ y) :
    (λ_ f).hom.1 = (λ_ f.1).hom :=
  rfl

/-- Second component of the left unitor's forward 2-cell in the uniform product bicategory. -/
@[simp]
lemma uniformProd_leftUnitor_hom_snd {x y : P × Q} (f : x ⟶ y) :
    (λ_ f).hom.2 = (λ_ f.2).hom :=
  rfl

/-- First component of the right unitor's forward 2-cell in the uniform product bicategory. -/
@[simp]
lemma uniformProd_rightUnitor_hom_fst {x y : P × Q} (f : x ⟶ y) :
    (ρ_ f).hom.1 = (ρ_ f.1).hom :=
  rfl

/-- Second component of the right unitor's forward 2-cell in the uniform product bicategory. -/
@[simp]
lemma uniformProd_rightUnitor_hom_snd {x y : P × Q} (f : x ⟶ y) :
    (ρ_ f).hom.2 = (ρ_ f.2).hom :=
  rfl

end UniformProd

end Bicategory.Prod

end CategoryTheory
