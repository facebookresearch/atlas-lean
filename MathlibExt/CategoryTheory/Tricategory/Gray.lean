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

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.Tactic.CategoryTheory.BicategoricalComp

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import MathlibExt.CategoryTheory.Transport

/-!
# Gray categories: component interface

A Gray-category is canonically a category enriched in the monoidal category `Gray` (Crans
Definition 2.3).  This file provides the component interface used for computation: a category of
objects and 1-cells, strict hom-bicategories, left and right whiskering, and an invertible
tensorator satisfying Crans's naturality, functoriality, unit, and associativity clauses.

Comparison of this interface with strict cubical tricategories or with the equal-universe
Gray-enriched presentation is not asserted here. A universe-polymorphic enriched comparison
must accommodate the canonical max tower `Gray.{max V W X, max V W, V}`.

The tensorator orientation is inverse to Crans's displayed `δ #₀ γ`: `tensorator η θ` runs from
`(η ▷ₖ g) ≫ (f' ◁ₖ θ)` to `(f ◁ₖ θ) ≫ (η ▷ₖ g')`.  Invertibility makes this a convention.

Sources checked against Crans, TAC 5 (1999), Definition 2.3 and pp. 18–20, and Gurski Theorem
6.2.1(2) (printed p. 76). -/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe x w v u

/-!
## The underlying data

Composition of 0- and 1-cells is a plain `Category` structure on `B`, so associativity and
unitality of 1-cells hold *on the nose*.  Each hom is a strict 2-category.
-/

/-- The data underlying a Gray-category: a (strict) category whose hom-types are strict
2-categories, together with whiskering operations on 2- and 3-cells. -/
class GrayCategoryStruct (B : Type u) extends Category.{v} B where
  /-- Each hom-type is a bicategory: its objects, 1-cells and 2-cells are the 1-, 2- and
  3-cells of the Gray-category. -/
  homBicategory (a b : B) : Bicategory.{x, w} (a ⟶ b) := by infer_instance
  /-- Each hom-bicategory is a *strict* 2-category. -/
  homStrict (a b : B) : @Bicategory.Strict (a ⟶ b) (homBicategory a b) := by infer_instance
  /-- Whiskering a 2-cell by a 1-cell on the left. -/
  whiskerL {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (θ : g ⟶ h) : f ≫ g ⟶ f ≫ h
  /-- Whiskering a 2-cell by a 1-cell on the right. -/
  whiskerR {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) : f ≫ h ⟶ g ≫ h
  /-- Whiskering a 3-cell by a 1-cell on the left. -/
  whiskerL₃ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {θ θ' : g ⟶ h} (Γ : θ ⟶ θ') :
      whiskerL f θ ⟶ whiskerL f θ'
  /-- Whiskering a 3-cell by a 1-cell on the right. -/
  whiskerR₃ {a b c : B} {f g : a ⟶ b} {η η' : f ⟶ g} (Γ : η ⟶ η') (h : b ⟶ c) :
      whiskerR η h ⟶ whiskerR η' h

/- These projections are deliberately only module-local instances.  Exporting them globally would
give `Bicategory (a ⟶ b)` two potentially non-definitionally-equal sources as soon as a type
carries both `GrayCategoryStruct` and `TricategoryStruct`.  A consumer working only with the Gray
interface can install these two named projections locally. -/
attribute [instance_reducible, local instance] GrayCategoryStruct.homBicategory
attribute [local instance] GrayCategoryStruct.homStrict

namespace GrayCategoryStruct

@[inherit_doc] scoped infixr:81 " ◁ₖ " => GrayCategoryStruct.whiskerL
@[inherit_doc] scoped infixl:81 " ▷ₖ " => GrayCategoryStruct.whiskerR
@[inherit_doc] scoped infixr:81 " ◁₃ₖ " => GrayCategoryStruct.whiskerL₃
@[inherit_doc] scoped infixl:81 " ▷₃ₖ " => GrayCategoryStruct.whiskerR₃

end GrayCategoryStruct

open GrayCategoryStruct in
/-- Whiskering is strictly 2-functorial, and strictly compatible with composition of 1-cells.

The `eqToHom`s are unavoidable: `(f ≫ g) ≫ h` and `f ≫ (g ≫ h)` are *equal* 1-cells, but the
2-cells between them live in types indexed by those 1-cells, so the two sides of, e.g.,
`comp_whiskerL` have equal-but-not-syntactically-equal types.  This is exactly the device
Mathlib uses in `Bicategory.Strict`. -/
class GrayCategoryOps (B : Type u) extends GrayCategoryStruct.{x, w, v} B where
  /-- `f ◁ₖ -` preserves identity 3-cells. -/
  whiskerL₃_id {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (θ : g ⟶ h) :
      f ◁₃ₖ 𝟙 θ = 𝟙 (f ◁ₖ θ) := by cat_disch
  /-- `f ◁ₖ -` preserves composition of 3-cells. -/
  whiskerL₃_comp {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {θ θ' θ'' : g ⟶ h}
      (Γ : θ ⟶ θ') (Δ : θ' ⟶ θ'') : f ◁₃ₖ (Γ ≫ Δ) = (f ◁₃ₖ Γ) ≫ (f ◁₃ₖ Δ) := by cat_disch
  /-- `- ▷ₖ h` preserves identity 3-cells. -/
  whiskerR₃_id {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
      (𝟙 η) ▷₃ₖ h = 𝟙 (η ▷ₖ h) := by cat_disch
  /-- `- ▷ₖ h` preserves composition of 3-cells. -/
  whiskerR₃_comp {a b c : B} {f g : a ⟶ b} {η η' η'' : f ⟶ g} (Γ : η ⟶ η') (Δ : η' ⟶ η'')
      (h : b ⟶ c) : (Γ ≫ Δ) ▷₃ₖ h = (Γ ▷₃ₖ h) ≫ (Δ ▷₃ₖ h) := by cat_disch
  /-- `f ◁ₖ -` preserves identity 2-cells. -/
  whiskerL_id₂ {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : f ◁ₖ 𝟙 g = 𝟙 (f ≫ g) := by cat_disch
  /-- `f ◁ₖ -` preserves vertical composition of 2-cells. -/
  whiskerL_comp₂ {a b c : B} (f : a ⟶ b) {g h k : b ⟶ c} (θ : g ⟶ h) (θ' : h ⟶ k) :
      f ◁ₖ (θ ≫ θ') = (f ◁ₖ θ) ≫ (f ◁ₖ θ') := by cat_disch
  /-- `- ▷ₖ h` preserves identity 2-cells. -/
  whiskerR_id₂ {a b c : B} (f : a ⟶ b) (h : b ⟶ c) : (𝟙 f) ▷ₖ h = 𝟙 (f ≫ h) := by cat_disch
  /-- `- ▷ₖ h` preserves vertical composition of 2-cells. -/
  whiskerR_comp₂ {a b c : B} {f g k : a ⟶ b} (η : f ⟶ g) (η' : g ⟶ k) (h : b ⟶ c) :
      (η ≫ η') ▷ₖ h = (η ▷ₖ h) ≫ (η' ▷ₖ h) := by cat_disch
  /-- `f ◁ₖ -` preserves *left whiskering inside the hom-bicategory*.

  This and the next three fields are what make `f ◁ₖ -` and `- ▷ₖ h` **2-functors** rather than
  merely functors at each level (Crans, *A tensor product for Gray-categories*, Def. 2.3(iii);
  Gurski Prop. 5.2.2 via `StrictFunctor.map₂_whiskerLeft`).  Without them, preservation of
  identities and of vertical composition is all that is imposed, and the hom-wise action on
  3-cells is unconstrained relative to the action on 2-cells. -/
  whiskerL₃_whiskerLeft {a b c : B} (f : a ⟶ b) {g h m : b ⟶ c} (θ : g ⟶ h) {k l : h ⟶ m}
      (Γ : k ⟶ l) :
      f ◁₃ₖ (θ ◁ Γ) =
        eqToHom (whiskerL_comp₂ f θ k) ≫ ((f ◁ₖ θ) ◁ (f ◁₃ₖ Γ)) ≫
          eqToHom (whiskerL_comp₂ f θ l).symm := by
    cat_disch
  /-- `f ◁ₖ -` preserves *right whiskering inside the hom-bicategory*. -/
  whiskerL₃_whiskerRight {a b c : B} (f : a ⟶ b) {g h m : b ⟶ c} {θ θ' : g ⟶ h} (Γ : θ ⟶ θ')
      (k : h ⟶ m) :
      f ◁₃ₖ (Γ ▷ k) =
        eqToHom (whiskerL_comp₂ f θ k) ≫ ((f ◁₃ₖ Γ) ▷ (f ◁ₖ k)) ≫
          eqToHom (whiskerL_comp₂ f θ' k).symm := by
    cat_disch
  /-- `- ▷ₖ h` preserves *left whiskering inside the hom-bicategory*. -/
  whiskerR₃_whiskerLeft {a b c : B} {f g m : a ⟶ b} (η : f ⟶ g) {k l : g ⟶ m} (Γ : k ⟶ l)
      (h : b ⟶ c) :
      (η ◁ Γ) ▷₃ₖ h =
        eqToHom (whiskerR_comp₂ η k h) ≫ ((η ▷ₖ h) ◁ (Γ ▷₃ₖ h)) ≫
          eqToHom (whiskerR_comp₂ η l h).symm := by
    cat_disch
  /-- `- ▷ₖ h` preserves *right whiskering inside the hom-bicategory*. -/
  whiskerR₃_whiskerRight {a b c : B} {f g m : a ⟶ b} {η η' : f ⟶ g} (Γ : η ⟶ η') (k : g ⟶ m)
      (h : b ⟶ c) :
      (Γ ▷ k) ▷₃ₖ h =
        eqToHom (whiskerR_comp₂ η k h) ≫ ((Γ ▷₃ₖ h) ▷ (k ▷ₖ h)) ≫
          eqToHom (whiskerR_comp₂ η' k h).symm := by
    cat_disch
  /-- Whiskering by an identity 1-cell on the left does nothing. -/
  id_whiskerL {a b : B} {g h : a ⟶ b} (θ : g ⟶ h) :
      𝟙 a ◁ₖ θ = eqToHom (Category.id_comp g) ≫ θ ≫ eqToHom (Category.id_comp h).symm := by
    cat_disch
  /-- Whiskering by an identity 1-cell on the right does nothing. -/
  whiskerR_id {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
      η ▷ₖ 𝟙 b = eqToHom (Category.comp_id f) ≫ η ≫ eqToHom (Category.comp_id g).symm := by
    cat_disch
  /-- Left whiskering by a composite. -/
  comp_whiskerL {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h k : c ⟶ d} (θ : h ⟶ k) :
      (f ≫ g) ◁ₖ θ =
        eqToHom (Category.assoc f g h) ≫ (f ◁ₖ (g ◁ₖ θ)) ≫
          eqToHom (Category.assoc f g k).symm := by
    cat_disch
  /-- Right whiskering by a composite. -/
  whiskerR_comp {a b c d : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) (k : c ⟶ d) :
      η ▷ₖ (h ≫ k) =
        eqToHom (Category.assoc f h k).symm ≫ ((η ▷ₖ h) ▷ₖ k) ≫
          eqToHom (Category.assoc g h k) := by
    cat_disch
  /-- The two whiskerings commute (the "middle four" for a 2-cell in the middle slot). -/
  whiskerL_whiskerR {a b c d : B} (f : a ⟶ b) {g h : b ⟶ c} (θ : g ⟶ h) (k : c ⟶ d) :
      (f ◁ₖ θ) ▷ₖ k =
        eqToHom (Category.assoc f g k) ≫ (f ◁ₖ (θ ▷ₖ k)) ≫
          eqToHom (Category.assoc f h k).symm := by
    cat_disch
  /-- **Crans (iv), 3-cell level.**  `𝟙 a ◁ₖ -` is the identity *2-functor*, so it is the identity
  on 3-cells too, not merely on 1- and 2-cells.  `id_whiskerL` gives the 1-cell (i.e. 2-cell of
  `B`) component; this field gives the 2-cell (i.e. 3-cell of `B`) component. -/
  id₁_whiskerL₃ {a b : B} {g h : a ⟶ b} {θ θ' : g ⟶ h} (Γ : θ ⟶ θ') :
      𝟙 a ◁₃ₖ Γ =
        eqToHom (id_whiskerL θ) ≫
          (eqToHom (Category.id_comp g) ◁ (Γ ▷ eqToHom (Category.id_comp h).symm)) ≫
          eqToHom (id_whiskerL θ').symm := by
    cat_disch
  /-- **Crans (iv), 3-cell level, right-handed.** -/
  whiskerR₃_id₁ {a b : B} {f g : a ⟶ b} {η η' : f ⟶ g} (Γ : η ⟶ η') :
      Γ ▷₃ₖ 𝟙 b =
        eqToHom (whiskerR_id η) ≫
          (eqToHom (Category.comp_id f) ◁ (Γ ▷ eqToHom (Category.comp_id g).symm)) ≫
          eqToHom (whiskerR_id η').symm := by
    cat_disch
  /-- **Crans (ix)** at `(p,q,r) = (0,0,2)`: associativity of `#₀` when the top-dimensional
  argument is a 3-cell.  This is the 3-cell component of `comp_whiskerL`. -/
  comp_whiskerL₃ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h k : c ⟶ d} {θ θ' : h ⟶ k}
      (Γ : θ ⟶ θ') :
      (f ≫ g) ◁₃ₖ Γ =
        eqToHom (comp_whiskerL f g θ) ≫
          (eqToHom (Category.assoc f g h) ◁
            ((f ◁₃ₖ (g ◁₃ₖ Γ)) ▷ eqToHom (Category.assoc f g k).symm)) ≫
          eqToHom (comp_whiskerL f g θ').symm := by
    cat_disch
  /-- **Crans (ix)** at `(p,q,r) = (2,0,0)`.  The 3-cell component of `whiskerR_comp`. -/
  whiskerR₃_comp₁ {a b c d : B} {f g : a ⟶ b} {η η' : f ⟶ g} (Γ : η ⟶ η') (h : b ⟶ c)
      (k : c ⟶ d) :
      Γ ▷₃ₖ (h ≫ k) =
        eqToHom (whiskerR_comp η h k) ≫
          (eqToHom (Category.assoc f h k).symm ◁
            (((Γ ▷₃ₖ h) ▷₃ₖ k) ▷ eqToHom (Category.assoc g h k))) ≫
          eqToHom (whiskerR_comp η' h k).symm := by
    cat_disch
  /-- **Crans (ix)** at `(p,q,r) = (0,2,0)`.  The 3-cell component of `whiskerL_whiskerR`. -/
  whiskerL₃_whiskerR₃ {a b c d : B} (f : a ⟶ b) {g h : b ⟶ c} {θ θ' : g ⟶ h} (Γ : θ ⟶ θ')
      (k : c ⟶ d) :
      (f ◁₃ₖ Γ) ▷₃ₖ k =
        eqToHom (whiskerL_whiskerR f θ k) ≫
          (eqToHom (Category.assoc f g k) ◁
            ((f ◁₃ₖ (Γ ▷₃ₖ k)) ▷ eqToHom (Category.assoc f h k).symm)) ≫
          eqToHom (whiskerL_whiskerR f θ' k).symm := by
    cat_disch

namespace GrayCategoryOps

attribute [simp, reassoc] whiskerL₃_id whiskerL₃_comp whiskerR₃_id whiskerR₃_comp
  whiskerL_id₂ whiskerL_comp₂ whiskerR_id₂ whiskerR_comp₂

/-!
### A transport API for the mixed instances of Crans (ix)

The three remaining instances of Crans's associativity clause (ix) — at `(p,q,r)` equal to
`(1,1,0)`, `(1,0,1)` and `(0,1,1)` — are the ones in which **two** of the three arguments are
2-cells, so the horizontal composite is the interchanger and the third argument is a 1-cell.
Unlike every other clause, their two sides do not have `eqToHom`-conjugate *sources* by a single
field: identifying the sources needs a chain of three earlier fields.  The lemmas below do that
chain once and for all, so the three axioms can be stated in exactly the same
`eqToHom p ≫ _ ≫ eqToHom q` shape as `comp_whiskerL₃`, `whiskerR₃_comp₁`, `whiskerL₃_whiskerR₃`.
-/

open GrayCategoryStruct

variable {B : Type u} [GrayCategoryOps.{x, w, v} B]

/-- `whiskerR_comp` read in the direction that eliminates the *iterated* right whiskering.  (The
field itself eliminates the whiskering by a composite; both directions are needed.) -/
theorem whiskerR_whiskerR {a b c d : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) (k : c ⟶ d) :
    (η ▷ₖ h) ▷ₖ k =
      eqToHom (Category.assoc f h k) ≫ (η ▷ₖ (h ≫ k)) ≫
        eqToHom (Category.assoc g h k).symm := by
  rw [whiskerR_comp]; simp

/-- Source object of Crans (ix) at `(1,1,0)`: the source of `Σ_{η,θ}`, whiskered by `k`. -/
theorem tensoratorSrc_whiskerR {a b c d : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') (k : c ⟶ d) :
    ((η ▷ₖ g) ≫ (f' ◁ₖ θ)) ▷ₖ k =
      eqToHom (Category.assoc f g k) ≫
        ((η ▷ₖ (g ≫ k)) ≫ (f' ◁ₖ (θ ▷ₖ k))) ≫ eqToHom (Category.assoc f' g' k).symm := by
  rw [whiskerR_comp₂]
  exact eqToHom_conj_comp (Category.assoc f g k) (Category.assoc f' g k)
    (Category.assoc f' g' k) (whiskerR_whiskerR η g k) (whiskerL_whiskerR f' θ k)

/-- Target object of Crans (ix) at `(1,1,0)`. -/
theorem tensoratorTgt_whiskerR {a b c d : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') (k : c ⟶ d) :
    ((f ◁ₖ θ) ≫ (η ▷ₖ g')) ▷ₖ k =
      eqToHom (Category.assoc f g k) ≫
        ((f ◁ₖ (θ ▷ₖ k)) ≫ (η ▷ₖ (g' ≫ k))) ≫ eqToHom (Category.assoc f' g' k).symm := by
  rw [whiskerR_comp₂]
  exact eqToHom_conj_comp (Category.assoc f g k) (Category.assoc f g' k)
    (Category.assoc f' g' k) (whiskerL_whiskerR f θ k) (whiskerR_whiskerR η g' k)

/-- Source object of Crans (ix) at `(1,0,1)`: the source of `Σ_{η ▷ₖ g, δ}`. -/
theorem tensoratorSrc_whiskerR_whiskerL {a b c d : B} {f f' : a ⟶ b} (g : b ⟶ c)
    {h h' : c ⟶ d} (η : f ⟶ f') (δ : h ⟶ h') :
    ((η ▷ₖ g) ▷ₖ h) ≫ ((f' ≫ g) ◁ₖ δ) =
      eqToHom (Category.assoc f g h) ≫
        ((η ▷ₖ (g ≫ h)) ≫ (f' ◁ₖ (g ◁ₖ δ))) ≫ eqToHom (Category.assoc f' g h').symm :=
  eqToHom_conj_comp (Category.assoc f g h) (Category.assoc f' g h) (Category.assoc f' g h')
    (whiskerR_whiskerR η g h) (comp_whiskerL f' g δ)

/-- Target object of Crans (ix) at `(1,0,1)`. -/
theorem tensoratorTgt_whiskerR_whiskerL {a b c d : B} {f f' : a ⟶ b} (g : b ⟶ c)
    {h h' : c ⟶ d} (η : f ⟶ f') (δ : h ⟶ h') :
    ((f ≫ g) ◁ₖ δ) ≫ ((η ▷ₖ g) ▷ₖ h') =
      eqToHom (Category.assoc f g h) ≫
        ((f ◁ₖ (g ◁ₖ δ)) ≫ (η ▷ₖ (g ≫ h'))) ≫ eqToHom (Category.assoc f' g h').symm :=
  eqToHom_conj_comp (Category.assoc f g h) (Category.assoc f g h') (Category.assoc f' g h')
    (comp_whiskerL f g δ) (whiskerR_whiskerR η g h')

/-- Source object of Crans (ix) at `(0,1,1)`: the source of `Σ_{f ◁ₖ θ, δ}`. -/
theorem tensoratorSrc_whiskerL {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} {h h' : c ⟶ d}
    (θ : g ⟶ g') (δ : h ⟶ h') :
    ((f ◁ₖ θ) ▷ₖ h) ≫ ((f ≫ g') ◁ₖ δ) =
      eqToHom (Category.assoc f g h) ≫
        (f ◁ₖ ((θ ▷ₖ h) ≫ (g' ◁ₖ δ))) ≫ eqToHom (Category.assoc f g' h').symm := by
  rw [whiskerL_comp₂]
  exact eqToHom_conj_comp (Category.assoc f g h) (Category.assoc f g' h)
    (Category.assoc f g' h') (whiskerL_whiskerR f θ h) (comp_whiskerL f g' δ)

/-- Target object of Crans (ix) at `(0,1,1)`. -/
theorem tensoratorTgt_whiskerL {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} {h h' : c ⟶ d}
    (θ : g ⟶ g') (δ : h ⟶ h') :
    ((f ≫ g) ◁ₖ δ) ≫ ((f ◁ₖ θ) ▷ₖ h') =
      eqToHom (Category.assoc f g h) ≫
        (f ◁ₖ ((g ◁ₖ δ) ≫ (θ ▷ₖ h'))) ≫ eqToHom (Category.assoc f g' h').symm := by
  rw [whiskerL_comp₂]
  exact eqToHom_conj_comp (Category.assoc f g h) (Category.assoc f g h')
    (Category.assoc f g' h') (comp_whiskerL f g δ) (whiskerL_whiskerR f θ h')

end GrayCategoryOps

/-!
## Gray-categories

The one piece of weak structure: the **interchanger** (tensorator).  In a strict 3-category the
two ways of whiskering `η : f ⟹ f'` and `θ : g ⟹ g'` past each other agree on the nose; in a
Gray-category they agree only up to a specified invertible 3-cell.
-/

open GrayCategoryStruct GrayCategoryOps in
/-- Component interface intended to model a **Gray-category**: strict lower-dimensional
composition together with a specified interchanger. The associated reversed-factor cubical data,
with its component naturality, additivity and unit laws, is supplied by
`MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentCubicalData` and its companion
modules. No comparison with strict cubical tricategories or categories enriched in
`(2Cat, ⊗_Gray)` is asserted here. Taking every `tensorator`
to be an identity gives the strict-interchange specialization of this interface. -/
class GrayCategory (B : Type u) extends GrayCategoryOps.{x, w, v} B where
  /-- The interchanger / tensorator `Σ_{η,θ}`: the two ways of whiskering `η` and `θ` past
  each other agree only up to this invertible 3-cell. -/
  tensorator {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
      (η ▷ₖ g) ≫ (f' ◁ₖ θ) ≅ (f ◁ₖ θ) ≫ (η ▷ₖ g')
  /-- `Σ` is natural in its first variable. -/
  tensorator_naturality_left {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {η η' : f ⟶ f'}
      (Γ : η ⟶ η') (θ : g ⟶ g') :
      ((Γ ▷₃ₖ g) ▷ (f' ◁ₖ θ)) ≫ (tensorator η' θ).hom =
        (tensorator η θ).hom ≫ ((f ◁ₖ θ) ◁ (Γ ▷₃ₖ g')) := by cat_disch
  /-- `Σ` is natural in its second variable. -/
  tensorator_naturality_right {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f')
      {θ θ' : g ⟶ g'} (Δ : θ ⟶ θ') :
      ((η ▷ₖ g) ◁ (f' ◁₃ₖ Δ)) ≫ (tensorator η θ').hom =
        (tensorator η θ).hom ≫ ((f ◁₃ₖ Δ) ▷ (η ▷ₖ g')) := by cat_disch
  /-- `Σ` is trivial when the first variable is an identity 2-cell. -/
  tensorator_id_left {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (θ : g ⟶ g') :
      (tensorator (𝟙 f) θ).hom =
        (eqToHom (whiskerR_id₂ f g) ▷ (f ◁ₖ θ)) ⊗≫
          ((f ◁ₖ θ) ◁ eqToHom (whiskerR_id₂ f g').symm) := by
    cat_disch
  /-- `Σ` is trivial when the second variable is an identity 2-cell. -/
  tensorator_id_right {a b c : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
      (tensorator η (𝟙 g)).hom =
        ((η ▷ₖ g) ◁ eqToHom (whiskerL_id₂ f' g)) ⊗≫
          (eqToHom (whiskerL_id₂ f g).symm ▷ (η ▷ₖ g)) := by
    cat_disch
  /-- `Σ` is additive in its first variable. -/
  tensorator_comp_left {a b c : B} {f f' f'' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f')
      (η' : f' ⟶ f'') (θ : g ⟶ g') :
      (tensorator (η ≫ η') θ).hom =
        (eqToHom (whiskerR_comp₂ η η' g) ▷ (f'' ◁ₖ θ)) ⊗≫
          ((η ▷ₖ g) ◁ (tensorator η' θ).hom) ⊗≫
          ((tensorator η θ).hom ▷ (η' ▷ₖ g')) ⊗≫
          ((f ◁ₖ θ) ◁ eqToHom (whiskerR_comp₂ η η' g').symm) := by
    cat_disch
  /-- `Σ` is additive in its second variable. -/
  tensorator_comp_right {a b c : B} {f f' : a ⟶ b} {g g' g'' : b ⟶ c} (η : f ⟶ f')
      (θ : g ⟶ g') (θ' : g' ⟶ g'') :
      (tensorator η (θ ≫ θ')).hom =
        ((η ▷ₖ g) ◁ eqToHom (whiskerL_comp₂ f' θ θ')) ⊗≫
          ((tensorator η θ).hom ▷ (f' ◁ₖ θ')) ⊗≫
          ((f ◁ₖ θ) ◁ (tensorator η θ').hom) ⊗≫
          (eqToHom (whiskerL_comp₂ f θ θ').symm ▷ (η ▷ₖ g'')) := by
    cat_disch
  /-- **Crans (ix)** at `(p,q,r) = (1,1,0)`: `(η #₀ θ) #₀ k = η #₀ (θ #₀ k)`, i.e. the
  interchanger is compatible with right whiskering by a 1-cell.  Because the two sides live over
  `(f ≫ g) ≫ k` and `f ≫ (g ≫ k)` respectively, the identification of their sources and targets
  is the composite of three earlier fields, packaged as `tensoratorSrc_whiskerR` and
  `tensoratorTgt_whiskerR`. -/
  tensorator_whiskerR₃ {a b c d : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g')
      (k : c ⟶ d) :
      (tensorator η θ).hom ▷₃ₖ k =
        eqToHom (tensoratorSrc_whiskerR η θ k) ≫
          (eqToHom (Category.assoc f g k) ◁
            ((tensorator η (θ ▷ₖ k)).hom ▷ eqToHom (Category.assoc f' g' k).symm)) ≫
          eqToHom (tensoratorTgt_whiskerR η θ k).symm := by
    cat_disch
  /-- **Crans (ix)** at `(p,q,r) = (1,0,1)`: `(η #₀ g) #₀ δ = η #₀ (g #₀ δ)`, i.e. the two ways of
  inserting a 1-cell *between* the two 2-cells being interchanged agree. -/
  tensorator_whiskerR_whiskerL {a b c d : B} {f f' : a ⟶ b} (g : b ⟶ c) {h h' : c ⟶ d}
      (η : f ⟶ f') (δ : h ⟶ h') :
      (tensorator (η ▷ₖ g) δ).hom =
        eqToHom (tensoratorSrc_whiskerR_whiskerL g η δ) ≫
          (eqToHom (Category.assoc f g h) ◁
            ((tensorator η (g ◁ₖ δ)).hom ▷ eqToHom (Category.assoc f' g h').symm)) ≫
          eqToHom (tensoratorTgt_whiskerR_whiskerL g η δ).symm := by
    cat_disch
  /-- **Crans (ix)** at `(p,q,r) = (0,1,1)`: `(f #₀ θ) #₀ δ = f #₀ (θ #₀ δ)`, i.e. the
  interchanger is compatible with left whiskering by a 1-cell. -/
  whiskerL₃_tensorator {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} {h h' : c ⟶ d} (θ : g ⟶ g')
      (δ : h ⟶ h') :
      (tensorator (f ◁ₖ θ) δ).hom =
        eqToHom (tensoratorSrc_whiskerL f θ δ) ≫
          (eqToHom (Category.assoc f g h) ◁
            ((f ◁₃ₖ (tensorator θ δ).hom) ▷ eqToHom (Category.assoc f g' h').symm)) ≫
          eqToHom (tensoratorTgt_whiskerL f θ δ).symm := by
    cat_disch

end CategoryTheory
