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

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Swap
public import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.Bundled
public import Mathlib.CategoryTheory.Enriched.Basic

import MathlibExt.CategoryTheory.Transport

/-!
# The Gray tensor as a corepresenting object and `EnrichedCategory Gray`

`cubFunctor A B : Gray ⥤ Type _` packages cubical functors so that Gurski Theorem 5.2.6 is
expressed by Mathlib's `Functor.CorepresentableBy`; uniqueness of tensor objects then follows from
`CorepresentableBy.uniqueUpToIso`.  The final section records the three fields of Crans's
`EnrichedCategory Gray B` presentation.  A bare `MonoidalCategory Gray` is intentionally only a
section parameter: any future comparison theorem must pin the monoidal product to the Gray tensor.

The bundled `Cub.swap` uses the generic variable swap from `Gray.Cubical.Swap`, which preserves
all five cubical laws at independent source and target universe triples.
-/

@[expose] public section

universe x w v u₁ xC wC vC xD wD vD xE wE vE

namespace CategoryTheory.GrayMonoidal

open Bicategory CategoryTheory.Gray MonoidalCategory

noncomputable section

/-! ## Cubical functors, bundled -/

set_option backward.isDefEq.respectTransparency false in
/-- The five cubical axioms are preserved by postcomposition with a strict 2-functor. -/
lemma isCubical_postcomp {A B : Gray.{x, w, v}} {D : Gray.{xD, wD, vD}}
    {E : Gray.{xE, wE, vE}} {obj : A → B → D}
    (F : CubicalData A.α B.α D.α obj) (hF : IsCubical F) (G : Gray.Hom D E) :
    IsCubical (A := A.α) (B := B.α) (C := E.α) (obj := fun a b => G.obj (obj a b))
      { left := fun b => (F.left b).comp G.functor
        right := fun a => (F.right a).comp G.functor
        γ := fun {_ _} f {_ _} g =>
          eqToIso (G.functor.map_comp _ _).symm ≪≫ G.functor.map₂Iso (F.γ f g) ≪≫
            eqToIso (G.functor.map_comp _ _) } := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b b' g
    dsimp only [CategoryTheory.Gray.StrictFunctor.comp]
    change
      (eqToIso (G.functor.map_comp ((F.right a).map g) ((F.left b').map (𝟙 a))).symm).hom ≫
          G.functor.map₂ (F.γ (𝟙 a) g).hom ≫
          (eqToIso (G.functor.map_comp ((F.left b).map (𝟙 a)) ((F.right a).map g))).hom =
        (eqToHom (by simp) :
          G.functor.map ((F.right a).map g) ≫ G.functor.map ((F.left b').map (𝟙 a)) ⟶
            G.functor.map ((F.left b).map (𝟙 a)) ≫ G.functor.map ((F.right a).map g))
    rw [hF.γ_id_left g]
    simp only [StrictFunctor.map₂_eqToHom, eqToIso.hom, eqToHom_trans]
  · intro a a' f b
    dsimp only [CategoryTheory.Gray.StrictFunctor.comp]
    change
      (eqToIso (G.functor.map_comp ((F.right a).map (𝟙 b)) ((F.left b).map f)).symm).hom ≫
          G.functor.map₂ (F.γ f (𝟙 b)).hom ≫
          (eqToIso (G.functor.map_comp ((F.left b).map f) ((F.right a').map (𝟙 b)))).hom =
        (eqToHom (by simp) :
          G.functor.map ((F.right a).map (𝟙 b)) ≫ G.functor.map ((F.left b).map f) ⟶
            G.functor.map ((F.left b).map f) ≫ G.functor.map ((F.right a').map (𝟙 b)))
    rw [hF.γ_id_right f b]
    simp only [StrictFunctor.map₂_eqToHom, eqToIso.hom, eqToHom_trans]
  · intro a a' f f' α b b' g g' β
    dsimp only [CategoryTheory.Gray.StrictFunctor.comp]
    refine eqToHom_conj_inj (G.functor.map_comp _ _) (G.functor.map_comp _ _).symm ?_
    have h := congrArg (fun t => G.functor.map₂ t) (hF.γ_naturality α β)
    simp only [StrictFunctor.map₂_comp, StrictFunctor.map₂_whiskerLeft,
      StrictFunctor.map₂_whiskerRight, StrictFunctor.map₂Iso_hom, Iso.trans_hom,
      eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id] at h ⊢
    exact h
  · intro a a' a'' f k b b' g
    dsimp only [CategoryTheory.Gray.StrictFunctor.comp]
    refine eqToHom_conj_inj (G.functor.map_comp _ _) (G.functor.map_comp _ _).symm ?_
    have h := congrArg (fun t => G.functor.map₂ t) (hF.γ_comp_left f k g)
    simp only [StrictFunctor.map₂_comp, StrictFunctor.map₂_whiskerLeft,
      StrictFunctor.map₂_whiskerRight, StrictFunctor.map₂_eqToHom,
      StrictFunctor.map₂Iso_hom, Iso.trans_hom, eqToIso.hom,
      Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id] at h ⊢
    exact h
  · intro a a' f b b' b'' g k
    dsimp only [CategoryTheory.Gray.StrictFunctor.comp]
    refine eqToHom_conj_inj (G.functor.map_comp _ _) (G.functor.map_comp _ _).symm ?_
    have h := congrArg (fun t => G.functor.map₂ t) (hF.γ_comp_right f g k)
    simp only [StrictFunctor.map₂_comp, StrictFunctor.map₂_whiskerLeft,
      StrictFunctor.map₂_whiskerRight, StrictFunctor.map₂_eqToHom,
      StrictFunctor.map₂Iso_hom, Iso.trans_hom, eqToIso.hom,
      Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id] at h ⊢
    exact h

/-- A cubical functor `A × B → C` between bundled strict 2-categories, with its object map
packaged in.  This is the value of the functor `Gray ⥤ Type _` that `A ⊗ B` must corepresent. -/
structure Cub (A B : Gray.{x, w, v}) (C : Gray.{xC, wC, vC}) where
  /-- The action on objects. -/
  obj : A → B → C
  /-- Gurski Prop 5.2.2. -/
  cubical : CubicalFunctor (A := A.α) (B := B.α) (C := C.α) obj

@[simp] lemma Gray.id_functor (A : Gray.{x, w, v}) :
    (𝟙 A : Gray.Hom A A).functor = StrictFunctor.id := rfl

@[simp] lemma Gray.comp_functor {A B C : Gray.{x, w, v}} (F : A ⟶ B) (G : B ⟶ C) :
    (F ≫ G).functor = F.functor.comp G.functor := rfl

/-- Extensionality for `CubicalFunctor`: `isCubical` is a `Prop`, so it is free. -/
lemma cubicalFunctor_ext {A B : Gray.{x, w, v}} {C : Gray.{xC, wC, vC}} {obj : A → B → C}
    {P Q : CubicalFunctor (A := A.α) (B := B.α) (C := C.α) obj}
    (h : P.toCubicalData = Q.toCubicalData) : P = Q := by
  cases P; cases Q; cases h; rfl

namespace Cub

variable {A B : Gray.{x, w, v}}

/-- Extensionality for `Cub`: the object map and the cubical structure.  `isCubical` is a `Prop`,
so it is free. -/
lemma ext {C : Gray.{xC, wC, vC}} {F F' : Cub A B C} (hobj : F.obj = F'.obj)
    (h : HEq F.cubical F'.cubical) : F = F' := by
  cases F; cases F'
  dsimp only at hobj h
  subst hobj; cases h; rfl

/-- Postcomposition of a cubical functor with a strict 2-functor.

The five axioms are each obtained by applying `G.map₂` to the corresponding axiom of `F` and
pushing the `eqToHom`s past `map₂_whiskerLeft` / `map₂_whiskerRight`.  Two mechanical points:

* the goal must first be `dsimp only [StrictFunctor.comp]`-ed.  `StrictFunctor.comp` is a plain
  `def`, so `simp`'s reducible-transparency matcher cannot see that `((F.left b).comp G).map f`
  and `G.map ((F.left b).map f)` are the same 1-cell, and that blocks even `Category.assoc`
  (whose implicit *object* arguments then fail to unify).  `dsimp only [StrictFunctor.comp_map]`
  is not enough: the offending occurrences sit in the type-determining argument of a whiskering.
* `G.map₂` of an axiom of `F` lives over `G.map (x ≫ y)`, the goal over `G.map x ≫ G.map y`;
  `eqToHom_conj_inj` bridges the two. -/
def postcomp {C : Gray.{xC, wC, vC}} {D : Gray.{xD, wD, vD}} (F : Cub A B C)
    (G : Gray.Hom C D) : Cub A B D where
  obj a b := G.obj (F.obj a b)
  cubical :=
    { left := fun b => (F.cubical.left b).comp G.functor
      right := fun a => (F.cubical.right a).comp G.functor
      γ := fun {_ _} f {_ _} g =>
        eqToIso (G.functor.map_comp _ _).symm ≪≫ G.functor.map₂Iso (F.cubical.γ f g) ≪≫
          eqToIso (G.functor.map_comp _ _)
      isCubical := isCubical_postcomp F.cubical.toCubicalData F.cubical.isCubical G }

@[simp] lemma postcomp_obj {C : Gray.{xC, wC, vC}} {D : Gray.{xD, wD, vD}} (F : Cub A B C)
    (G : Gray.Hom C D) (a : A) (b : B) :
    (F.postcomp G).obj a b = G.obj (F.obj a b) := rfl

/-- Postcomposing with the identity does nothing.  Everything but `γ` is `rfl`; `γ` picks up a
`𝟙 ≫ _ ≫ 𝟙`. -/
lemma postcomp_id {C : Gray.{xC, wC, vC}} (F : Cub A B C) : F.postcomp (𝟙 C) = F := by
  obtain ⟨o, ⟨⟨L, R, γ⟩, hc⟩⟩ := F
  refine Cub.ext rfl (heq_of_eq (cubicalFunctor_ext (congrArg (CubicalData.mk L R) ?_)))
  funext a a' f b b' g
  ext
  change 𝟙 _ ≫ (γ f g).hom ≫ 𝟙 _ = (γ f g).hom
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition is functorial. -/
lemma postcomp_compH {C : Gray.{xC, wC, vC}} {D : Gray.{xD, wD, vD}}
    {E : Gray.{xE, wE, vE}} (F : Cub A B C) (G : Gray.Hom C D) (H : Gray.Hom D E) :
    F.postcomp (Gray.Hom.comp G H) = (F.postcomp G).postcomp H := by
  refine Cub.ext rfl (heq_of_eq (cubicalFunctor_ext
    (congrArg (CubicalData.mk (fun b => (F.cubical.left b).comp (Gray.Hom.comp G H).functor)
      (fun a => (F.cubical.right a).comp (Gray.Hom.comp G H).functor)) ?_)))
  funext a a' f b b' g
  ext
  dsimp only [postcomp, Gray.Hom.comp, CategoryTheory.Gray.StrictFunctor.comp]
  simp only [Iso.trans_hom, eqToIso.hom, StrictFunctor.map₂Iso_hom, StrictFunctor.map₂_comp,
    StrictFunctor.map₂_eqToHom]
  exact eqToHom_regroup _ _ _ _ _ _ _

/-- Same-level compatibility wrapper for category-theoretic clients and rewriting. -/
lemma postcomp_comp {C D E : Gray.{x, w, v}} (F : Cub A B C) (G : C ⟶ D) (H : D ⟶ E) :
    F.postcomp (G ≫ H) = (F.postcomp G).postcomp H :=
  F.postcomp_compH G H

end Cub

section Swap

variable {A B : Gray.{x, w, v}} {D : Gray.{xD, wD, vD}}

/-- Swap a bundled cubical functor using the generic five-law variable swap. -/
def Cub.swap (F : Cub A B D) : Cub B A D where
  obj b a := F.obj a b
  cubical :=
    { left := fun a => F.cubical.right a
      right := fun b => F.cubical.left b
      γ := fun {_ _} g {_ _} f => (F.cubical.γ f g).symm
      isCubical := F.cubical.isCubical.swap }

@[simp] theorem Cub.swap_obj (F : Cub A B D) (b : B) (a : A) :
    F.swap.obj b a = F.obj a b := rfl

/-- Swapping twice recovers the complete original cubical functor. -/
theorem Cub.swap_swap (F : Cub A B D) : F.swap.swap = F := rfl

/-- Variable swap commutes with postcomposition by a strict 2-functor. -/
theorem Cub.swap_postcomp {D' : Gray.{xE, wE, vE}} (F : Cub A B D) (G : Gray.Hom D D') :
    (F.postcomp G).swap = F.swap.postcomp G := by
  with_unfolding_all
    refine Cub.ext rfl (heq_of_eq (cubicalFunctor_ext
      (congrArg (CubicalData.mk (fun a => (F.cubical.right a).comp G.functor)
        (fun b => (F.cubical.left b).comp G.functor)) ?_)))
    funext b b' g a a' f
    apply Iso.ext
    dsimp (config := { instances := true }) only [Cub.postcomp, Cub.swap]
    dsimp only [eqToIso]
    simp only [Iso.symm_hom, Iso.trans_inv, Iso.trans_hom,
      StrictFunctor.map₂Iso_inv, StrictFunctor.map₂Iso_hom, Category.assoc]

/-- Variable swap is a full correspondence at independent target universe levels. -/
def Cub.swapEquiv : Cub A B D ≃ Cub B A D where
  toFun := Cub.swap
  invFun := Cub.swap
  left_inv := Cub.swap_swap
  right_inv := Cub.swap_swap

end Swap

/-- The functor `C ↦ Cub(A, B; C)` that the Gray tensor product must corepresent. -/
def cubFunctor (A B : Gray.{x, w, v}) : Gray.{x, w, v} ⥤ Type max v w x where
  obj C := Cub A B C
  -- NOTE (v4.31 gotcha): morphisms in `Type u` are the one-field wrapper `TypeCat.Fun`,
  -- not bare functions, so the `⟨_⟩` is mandatory.
  map G := TypeCat.ofHom fun F => Cub.postcomp (A := A) (B := B) F G
  -- Functoriality of postcomposition: both laws are structure equalities whose `left`/`right`
  -- components are `rfl`; only `γ` needs the `eqToIso` bookkeeping to collapse.
  map_id := by intros; ext F; exact F.postcomp_id
  map_comp := by intros; ext F; exact F.postcomp_comp _ _

/-- Evaluation of `cubFunctor` on a morphism is postcomposition. -/
lemma cubFunctor_map_apply {A B D E : Gray.{x, w, v}} (H : D ⟶ E) (P : Cub A B D) :
    (cubFunctor A B).map H P = P.postcomp H := rfl

/-- The universal-property predicate corresponding to Gurski Theorem 5.2.6.

`IsTensorOf A B T` asserts that `T` corepresents `Cub(A,B;−)`.  This module does not construct a
tensor object or prove that a `CorepresentableBy` witness exists.  Conditionally on such witnesses,
`Functor.CorepresentableBy.uniqueUpToIso` gives the canonical isomorphism between tensor objects. -/
abbrev IsTensorOf (A B T : Gray.{x, w, v}) : Type _ := (cubFunctor A B).CorepresentableBy T

/-- Corepresentability gives uniqueness of tensor objects directly through Mathlib. -/
example (A B T T' : Gray.{x, w, v}) (h : IsTensorOf A B T) (h' : IsTensorOf A B T') : T ≅ T' :=
  h.uniqueUpToIso h'

/-! ## A parameterized monoidal structure and `EnrichedCategory Gray` -/

-- The monoidal structure is a section variable rather than a global instance.  A bare
-- `MonoidalCategory Gray` does not distinguish the Gray tensor from the cartesian tensor, so
-- consumers must discharge it with the specifically constructed Gray monoidal structure.
variable [grayMonoidal : MonoidalCategory Gray.{x, w, v}]

section Assumed


/-- The enriched presentation of a Gray-category for the supplied monoidal structure on `Gray`.
It models Crans Definition 2.3 when that structure is the Gray tensor. -/
abbrev GrayCategory' (B : Type u₁) := EnrichedCategory Gray.{x, w, v} B

-- The three pieces of data, spelled out, to see what an unpacking theorem must consume.
example (B : Type u₁) [GrayCategory'.{x, w, v} B] (a b : B) : Gray.{x, w, v} := a ⟶[Gray] b

/-- The 1-cells `a ⟶ b` of the enriched presentation are the *objects* of the hom 2-category —
available directly as `.α`, with its `Bicategory` and `Bicategory.Strict` instances, without
going through `ForgetEnrichment`. -/
example (B : Type u₁) [GrayCategory'.{x, w, v} B] (a b : B) :
    Bicategory.{x, w} (a ⟶[Gray.{x, w, v}] b).α := inferInstance

/-- The identity is a strict 2-functor out of the unit 2-category, *not* an element of `.α`;
recovering `𝟙 a : a ⟶ a` from it needs `Terminal`-collapse. -/
example (B : Type u₁) [GrayCategory'.{x, w, v} B] (a : B) : 𝟙_ Gray.{x, w, v} ⟶ (a ⟶[Gray] a) :=
  eId _ a

/-- Composition is a strict 2-functor **out of the tensor** — this is the field whose unpacking
requires Theorem 5.2.6 as a usable bijection, not merely a monoidal structure. -/
example (B : Type u₁) [GrayCategory'.{x, w, v} B] (a b c : B) :
    (a ⟶[Gray.{x, w, v}] b) ⊗ (b ⟶[Gray] c) ⟶ (a ⟶[Gray] c) := eComp _ a b c

end Assumed

/-! ## Scope

`GrayCategory'` is the enriched presentation of Crans Definition 2.3. The examples above expose
its hom objects, their strict 2-category structure, the enriched identity, and enriched
composition. A bare `MonoidalCategory Gray` hypothesis does not identify its tensor with
one corepresenting cubical functors. This module does not construct that tensor or identify
the enriched presentation with Gurski's component presentation. -/

end

end CategoryTheory.GrayMonoidal
