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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.HComp
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Map2Iso

/-!
# Unit squares and mate calculus for pseudofunctors

This module implements the bicategory-generic unit-square calculus used for
opposite tricategory modifications, following Gurski Proposition A.2.3.
It proves that the mate of a naturality square is its inverse when the square
fits into a unit square, that pseudofunctors preserve unit squares, and that
the componentwise equivalence of pseudofunctors satisfies the unit-square
condition. The general modification-conjugate theorem
`CategoryTheory.Bicategory.mate_modification` lives in
`Bicategory.Adjunction.Mate.HComp`, which is imported here so consumers of this
module continue to resolve it.

## Main declarations

* `CategoryTheory.Bicategory.mateEquiv_comp_eq_id_of_unit_square` — mate is a retraction
* `CategoryTheory.Bicategory.mateEquiv_eq_inv_of_unit_square` — mate equals inverse
* `CategoryTheory.Bicategory.unitSquare_id` — identity adjunction unit square
* `CategoryTheory.Bicategory.Equivalence.appEquiv_unitSquare` — componentwise unit square
* `CategoryTheory.Bicategory.Equivalence.appEquiv_mateEquiv` — Gurski A.2.3
* `CategoryTheory.Pseudofunctor.StrongTrans.strongTrans_unitSquare` — argument-direction unit square
* `CategoryTheory.Pseudofunctor.StrongTrans.mapAdjunction_naturality` — mate of naturality at mate
* `CategoryTheory.Pseudofunctor.map₂_unitSquare` — pseudofunctor preserves unit squares
* `CategoryTheory.Pseudofunctor.mapAdjunction_mateEquiv` — pseudofunctor preserves mates

The generic `mate_modification` and its HEq-transported variants
`conj_mate_modification`, `conj_mate_modification_id` are provided by
`Bicategory.Adjunction.Mate.HComp`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Category Pseudofunctor

open scoped Pseudofunctor.StrongTrans

universe w v u

namespace Pseudofunctor

namespace StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u} [Bicategory.{w, v} C]

@[simp] private lemma id_app' {B C : Type*} [Bicategory B] [Bicategory C]
    (F : B ⥤ᵖ C) (a : B) : (𝟙 F : F ⟶ F).app a = 𝟙 (F.obj a) := rfl

private lemma id_naturality' {B C : Type*} [Bicategory B] [Bicategory C]
    (F : B ⥤ᵖ C) {x y : B} (u : x ⟶ y) :
    ((𝟙 F : F ⟶ F).naturality u).hom = (ρ_ (F.map u)).hom ≫ (λ_ (F.map u)).inv := by
  change ((StrongTrans.id F).naturality u).hom = _
  dsimp [StrongTrans.id]

private lemma comp_naturality' {B C : Type*} [Bicategory B] [Bicategory C]
    {F G H : B ⥤ᵖ C} (η : F ⟶ G) (θ : G ⟶ H) {x y : B} (u : x ⟶ y) :
    ((η ≫ θ).naturality u).hom =
      (α_ (F.map u) (η.app y) (θ.app y)).inv ≫ (η.naturality u).hom ▷ θ.app y ≫
        (α_ (η.app x) (G.map u) (θ.app y)).hom ≫ η.app x ◁ (θ.naturality u).hom ≫
        (α_ (η.app x) (θ.app x) (H.map u)).inv := by
  simp only [CategoryStruct.comp, StrongTrans.vcomp, StrongTrans.mkOfOplax, StrongTrans.toOplax,
    Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.StrongTrans.toOplax,
    Pseudofunctor.toOplax]
  rfl

end StrongTrans

end Pseudofunctor

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

section UnitSquare

variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c}
  {l₂ : e ⟶ f} {r₂ : f ⟶ e}

/-- If `N` fits into the *unit square* of `M` — the pasting that says the unit
of `adj₂` followed by `M` and `N` is the unit of `adj₁` — then `N` is a
retraction of the mate of `M`.

The hypothesis is, verbatim, the modification condition satisfied by the unit
of an adjoint equivalence of pseudofunctors; see
`Bicategory.Equivalence.appEquiv_mateEquiv`. -/
theorem mateEquiv_comp_eq_id_of_unit_square (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (M : g ≫ l₂ ⟶ l₁ ≫ h) (N : h ≫ r₂ ⟶ r₁ ≫ g)
    (hyp : g ◁ adj₂.unit ≫ (α_ _ _ _).inv ≫ M ▷ r₂ ≫ (α_ _ _ _).hom ≫ l₁ ◁ N ≫ (α_ _ _ _).inv
      = (ρ_ g).hom ≫ (λ_ g).inv ≫ adj₁.unit ▷ g) :
    mateEquiv adj₁ adj₂ M ≫ N = 𝟙 _ := by
  rw [mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ adj₂.unit ⊗≫ r₁ ◁ M ▷ r₂ ⊗≫
          (adj₁.counit ▷ (h ≫ r₂) ≫ 𝟙 _ ◁ N) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ adj₂.unit ⊗≫ r₁ ◁ M ▷ r₂ ⊗≫
          ((r₁ ≫ l₁) ◁ N ≫ adj₁.counit ▷ (r₁ ≫ g)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ r₁ ◁ (g ◁ adj₂.unit ≫ (α_ _ _ _).inv ≫ M ▷ r₂ ≫ (α_ _ _ _).hom ≫
          l₁ ◁ N ≫ (α_ _ _ _).inv) ⊗≫ adj₁.counit ▷ r₁ ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ ((ρ_ g).hom ≫ (λ_ g).inv ≫ adj₁.unit ▷ g) ⊗≫
          adj₁.counit ▷ r₁ ▷ g ⊗≫ 𝟙 _ := by rw [hyp]
    _ = 𝟙 _ ⊗≫ rightZigzag adj₁.unit adj₁.counit ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ := by rw [adj₁.right_triangle]; bicategory

/-- `mateEquiv_comp_eq_id_of_unit_square` for an invertible `N`:
the mate of `M` **is** `N⁻¹`. -/
theorem mateEquiv_eq_inv_of_unit_square (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (M : g ≫ l₂ ⟶ l₁ ≫ h) (N : h ≫ r₂ ≅ r₁ ≫ g)
    (hyp : g ◁ adj₂.unit ≫ (α_ _ _ _).inv ≫ M ▷ r₂ ≫ (α_ _ _ _).hom ≫ l₁ ◁ N.hom ≫
        (α_ _ _ _).inv = (ρ_ g).hom ≫ (λ_ g).inv ≫ adj₁.unit ▷ g) :
    mateEquiv adj₁ adj₂ M = N.inv := by
  rw [← cancel_mono N.hom, N.inv_hom_id]
  exact mateEquiv_comp_eq_id_of_unit_square adj₁ adj₂ M N.hom hyp

end UnitSquare

/-- The unit square for the identity adjunctions. -/
theorem unitSquare_id {x y : B} (w : x ⟶ y) :
    w ◁ (Adjunction.id y).unit ≫ (α_ _ _ _).inv ≫ ((ρ_ w).hom ≫ (λ_ w).inv) ▷ 𝟙 y ≫
        (α_ _ _ _).hom ≫ 𝟙 x ◁ ((ρ_ w).hom ≫ (λ_ w).inv) ≫ (α_ _ _ _).inv
      = (ρ_ w).hom ≫ (λ_ w).inv ≫ (Adjunction.id x).unit ▷ w := by
  dsimp [Adjunction.id]
  bicategory

end Bicategory

namespace Bicategory

namespace Equivalence

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {P Q : A ⥤ᵖ D}

/-- **Gurski Prop A.2.3, unit square form.** For an adjoint equivalence `E` of
pseudofunctors, the componentwise unit square holds at each object. -/
theorem appEquiv_unitSquare (E : Bicategory.Equivalence P Q) {x y : A}
    (u : x ⟶ y) :
    P.map u ◁ (appEquiv E y).toAdjunction.unit ≫ (α_ _ _ _).inv ≫
        (E.hom.naturality u).hom ▷ (appEquiv E y).inv ≫ (α_ _ _ _).hom ≫
        E.hom.app x ◁ (E.inv.naturality u).hom ≫ (α_ _ _ _).inv
      = (ρ_ (P.map u)).hom ≫ (λ_ (P.map u)).inv ≫
        (appEquiv E x).toAdjunction.unit ▷ P.map u := by
  have h := E.unit.hom.as.naturality u
  dsimp only [Equivalence.toAdjunction_unit, appEquiv, modIsoApp_hom] at h ⊢
  simp only [StrongTrans.comp_app, Pseudofunctor.StrongTrans.id_app',
    Pseudofunctor.StrongTrans.id_naturality', Pseudofunctor.StrongTrans.comp_naturality'] at h ⊢
  simp only [Category.assoc] at h
  exact h

/-- **Gurski Prop A.2.3.** For an adjoint equivalence `E` of pseudofunctors,
the naturality 2-isomorphism of the chosen pseudo-inverse is the inverse mate
of the naturality 2-isomorphism of `E.hom`, with respect to the componentwise
adjunctions given by `appEquiv`. -/
theorem appEquiv_mateEquiv (E : Bicategory.Equivalence P Q) {x y : A}
    (u : x ⟶ y) :
    Bicategory.mateEquiv (appEquiv E x).toAdjunction (appEquiv E y).toAdjunction
        (E.hom.naturality u).hom = (E.inv.naturality u).inv :=
  Bicategory.mateEquiv_eq_inv_of_unit_square _ _ _ _ (appEquiv_unitSquare E u)

end Equivalence

end Bicategory

namespace Pseudofunctor

open scoped Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]

namespace StrongTrans

variable {F G : A ⥤ᵖ D}

/-- The unit square for a strong transformation's naturality, in the
**argument** direction. -/
theorem strongTrans_unitSquare (θ : StrongTrans F G) {x y : A}
    {u : x ⟶ y} {u' : y ⟶ x} (adju : u ⊣ u') :
    θ.app x ◁ mapUnit G u u' adju.unit ≫ (α_ _ _ _).inv ≫
        (θ.naturality u).inv ▷ G.map u' ≫ (α_ _ _ _).hom ≫
        F.map u ◁ (θ.naturality u').inv ≫ (α_ _ _ _).inv
      = (ρ_ (θ.app x)).hom ≫ (λ_ (θ.app x)).inv ≫ mapUnit F u u' adju.unit ▷ θ.app x := by
  have hnat' : θ.app x ◁ G.map₂ adju.unit
      = (θ.naturality (𝟙 x)).inv ≫ F.map₂ adju.unit ▷ θ.app x ≫
          (θ.naturality (u ≫ u')).hom := by
    rw [Iso.eq_inv_comp, θ.naturality_naturality adju.unit]
  have hcomp' : θ.app x ◁ (G.mapComp u u').hom
      = (θ.naturality (u ≫ u')).inv ≫ ((F.mapComp u u').hom ▷ θ.app x ≫ (α_ _ _ _).hom ≫
          F.map u ◁ (θ.naturality u').hom ≫ (α_ _ _ _).inv ≫
          (θ.naturality u).hom ▷ G.map u' ≫ (α_ _ _ _).hom) := by
    rw [Iso.eq_inv_comp, θ.naturality_comp u u']
  have hid' : θ.app x ◁ (G.mapId x).inv ≫ (θ.naturality (𝟙 x)).inv
      = (ρ_ (θ.app x)).hom ≫ (λ_ (θ.app x)).inv ≫ (F.mapId x).inv ▷ θ.app x := by
    rw [← cancel_epi ((θ.naturality (𝟙 x)).hom ≫ θ.app x ◁ (G.mapId x).hom)]
    simp only [naturality_id, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
      hom_inv_whiskerRight]
    rw [← StrongTrans.naturality_id_assoc]
    simp only [whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  simp only [mapUnit, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [hnat', hcomp']
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (θ.app x ◁ (G.mapId x).inv), hid']
  iterate 4
    try simp only [← Bicategory.comp_whiskerRight,
      ← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.comp_whiskerRight_assoc,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      id_whiskerRight, whiskerLeft_id,
      Category.id_comp, Category.comp_id]
  bicategory

/-- **The mate of a strong transformation's naturality square, in the
*argument* direction, is its naturality at the mate.** The horizontal companion
of Gurski A.2.3, which inverts the component legs; this inverts the argument legs. -/
theorem mapAdjunction_naturality (θ : StrongTrans F G) {x y : A}
    {u : x ⟶ y} {u' : y ⟶ x} (adju : u ⊣ u') :
    Bicategory.mateEquiv (F.mapAdjunction adju) (G.mapAdjunction adju)
      (θ.naturality u).inv = (θ.naturality u').hom :=
  Bicategory.mateEquiv_eq_inv_of_unit_square _ _ _ (θ.naturality u').symm
    (strongTrans_unitSquare θ adju)

end StrongTrans

section MapUnitSquare

variable {c d e f : A} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c}
  {l₂ : e ⟶ f} {r₂ : f ⟶ e}

/-- **A pseudofunctor preserves unit squares.** -/
theorem map₂_unitSquare (F : A ⥤ᵖ D) (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (M : g ≫ l₂ ⟶ l₁ ≫ h) (N : h ≫ r₂ ⟶ r₁ ≫ g)
    (hyp : g ◁ adj₂.unit ≫ (α_ _ _ _).inv ≫ M ▷ r₂ ≫ (α_ _ _ _).hom ≫ l₁ ◁ N ≫ (α_ _ _ _).inv
      = (ρ_ g).hom ≫ (λ_ g).inv ≫ adj₁.unit ▷ g) :
    F.map g ◁ mapUnit F l₂ r₂ adj₂.unit ≫ (α_ _ _ _).inv ≫
        ((F.mapComp g l₂).inv ≫ F.map₂ M ≫ (F.mapComp l₁ h).hom) ▷ F.map r₂ ≫ (α_ _ _ _).hom ≫
        F.map l₁ ◁ ((F.mapComp h r₂).inv ≫ F.map₂ N ≫ (F.mapComp r₁ g).hom) ≫ (α_ _ _ _).inv
      = (ρ_ (F.map g)).hom ≫ (λ_ (F.map g)).inv ≫ mapUnit F l₁ r₁ adj₁.unit ▷ F.map g := by
  have key := congrArg (fun u => F.map₂ u) hyp
  simp only [PrelaxFunctor.map₂_comp, map₂_whisker_left, map₂_whisker_right,
    map₂_associator, map₂_associator_inv, map₂_right_unitor,
    assocRHS, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc] at key
  simp only [mapUnit]
  rw [← cancel_epi (F.map g ◁ (F.mapId e).hom), ← cancel_epi (F.mapComp g (𝟙 e)).hom,
    ← cancel_mono ((F.mapComp l₁ r₁).inv ▷ F.map g),
    ← cancel_mono (F.mapComp (l₁ ≫ r₁) g).inv]
  simp only [map₂_leftUnitor_inv, Iso.trans_inv, whiskerRightIso_inv,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc] at key ⊢
  iterate 4
    try simp only [← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.comp_whiskerRight_assoc,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp] at key ⊢
  exact key

/-- **A pseudofunctor preserves mates.** -/
theorem mapAdjunction_mateEquiv (F : A ⥤ᵖ D) (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (M : g ≫ l₂ ⟶ l₁ ≫ h) (N : h ≫ r₂ ≅ r₁ ≫ g)
    (hyp : g ◁ adj₂.unit ≫ (α_ _ _ _).inv ≫ M ▷ r₂ ≫ (α_ _ _ _).hom ≫ l₁ ◁ N.hom ≫
        (α_ _ _ _).inv = (ρ_ g).hom ≫ (λ_ g).inv ≫ adj₁.unit ▷ g) :
    Bicategory.mateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂)
        ((F.mapComp g l₂).inv ≫ F.map₂ M ≫ (F.mapComp l₁ h).hom)
      = ((F.mapComp h r₂).symm ≪≫ F.map₂Iso N ≪≫ F.mapComp r₁ g).inv :=
  Bicategory.mateEquiv_eq_inv_of_unit_square _ _ _ _
    (map₂_unitSquare F adj₁ adj₂ M N.hom hyp)

end MapUnitSquare

end Pseudofunctor

end CategoryTheory
