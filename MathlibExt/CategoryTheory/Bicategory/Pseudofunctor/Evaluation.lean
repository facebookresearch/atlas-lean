/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Normalize.Using
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans

/-!
# Evaluation pseudofunctor and uncurrying

This module provides the evaluation pseudofunctor

`eval : Pseudofunctor B C × B ⥤ᵖ C`

where the first factor is the bicategory of pseudofunctors `B ⥤ᵖ C`
and strong transformations (scoped `Pseudofunctor.StrongTrans` instance).
On objects `(F,b)` it is `F.obj b`, and on 1-morphisms `(η,f)`
with `η : F ⟶ G` and `f : b ⟶ b'` it is

`eval.map (η,f) = η.app b ≫ G.map f`.

The 2-cell action on a modification `Γ : η ⟶ θ` and a 2-cell
`σ : f ⟶ g` is the whiskered composite
`(Γ.app b ▷ G.map f) ≫ (θ.app b ◁ G.map₂ σ)`.
The unit is `λ_ ≪≫ F.mapId` and the compositor is assembled from
`H.mapComp`, associators, whiskered associators, and the inverse
naturality cell `θ.naturality f`.

We implement the fully heterogeneous version with independent
`B : Type u₁ [Bicategory.{w₁, v₁} B]` and `C : Type u₂ [Bicategory.{w₂, v₂} C]`.
The product-bicategory instance `Bicategory.prod` and the scoped instance
`Bicategory (Pseudofunctor B C)` (`FunctorBicategory.Pseudo`) already support
this generality, so no extra universe transports are required. In particular
this covers the target use where a curried pseudofunctor from an independent
`Cat.{v₁,u₁}ᵒᵖ` lands in pseudofunctors `Cat.{v₂,u₂} ⥤ᵖ Cat.{max u₁ v₂, max u₁ u₂ v₁ v₂}`.

We reuse
* strong-transformation naturality `naturality_comp`, `naturality_id`,
  `naturality_naturality`,
* bicategorical whiskering and `whisker_exchange`,
* `Map2Iso` iso forms for `mapId`/`mapComp`,
* product coherence `prodMap`, `Bicategory.Prod.*`,
* pseudofunctor extensionality `ext'`/`comp_assoc`/`id_comp'`/`comp_id'`.

No bar-specific code is introduced.

Then `uncurry H := (prodMap H (id B)).comp eval` with independent
`A : Type u₃ [Bicategory.{w₃, v₃} A]` and its object, 1-cell and 2-cell projections.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

namespace Pseudofunctor

/-- Evaluation at an object: `(F,b) ↦ F.obj b`. -/
@[simp]
abbrev evalObj (p : Pseudofunctor B C × B) : C :=
  p.1.obj p.2

/-- Evaluation on 1-morphisms: `eval.map (η,f) = η.app b ≫ G.map f`.

- `a = (F, b₀)`, `b = (G, b₁)`, `f = (η, f₀)` with `η : F ⟶ G`,
  `f₀ : b₀ ⟶ b₁`.
- Result is `η.app b₀ ≫ G.map f₀ : F.obj b₀ ⟶ G.obj b₁`.
-/
@[simp]
def evalMap {a b : Pseudofunctor B C × B} (f : a ⟶ b) : evalObj a ⟶ evalObj b :=
  (f.1.app a.2) ≫ b.1.map f.2

/-- Evaluation on 2-morphisms.

Given `a = (F, a₂)`, `b = (G, b₂)`, `f = (η, f₀)`, `g = (θ, g₀)`,
`α = (Γ, σ)` with `Γ : η ⟶ θ` and `σ : f₀ ⟶ g₀`,
`eval.map₂ α = (Γ.app a₂ ▷ G.map f₀) ≫ (θ.app a₂ ◁ G.map₂ σ)`.
By `whisker_exchange` this equals the opposite whiskering order.
-/
@[simp]
def evalMap₂ {a b : Pseudofunctor B C × B} {f g : a ⟶ b} (α : f ⟶ g) :
    evalMap f ⟶ evalMap g :=
  (α.1.as.app a.2 ▷ b.1.map f.2) ≫ (g.1.app a.2 ◁ b.1.map₂ α.2)

/-- Unit isomorphism for evaluation: `eval.map 𝟙 (F,b) ≅ 𝟙 (F.obj b)`.

`𝟙 (F,b) = (𝟙 F, 𝟙 b)` and `eval.map (𝟙 F, 𝟙 b) = 𝟙 (F.obj b) ≫ F.map (𝟙 b)`.
The iso is `λ_ (F.map (𝟙 b)) ≪≫ F.mapId b`.
-/
def evalMapId (a : Pseudofunctor B C × B) :
    evalMap (𝟙 a) ≅ 𝟙 (evalObj a) :=
  (λ_ (a.1.map (𝟙 a.2))) ≪≫ a.1.mapId a.2

/-- Compositor for evaluation.

Let `a = (F,a₂)`, `b = (G,b₂)`, `c = (H,c₂)`,
`f = (η₁, f₁) : a ⟶ b`, `g = (η₂, g₁) : b ⟶ c`.
Then `f ≫ g = (η₁ ≫ η₂, f₁ ≫ g₁)` and
`eval.map (f ≫ g) = (η₁.app a₂ ≫ η₂.app a₂) ≫ H.map (f₁ ≫ g₁)`,
whereas `eval.map f ≫ eval.map g = (η₁.app a₂ ≫ G.map f₁) ≫ (η₂.app b₂ ≫ H.map g₁)`.
The iso chain is

`(X≫Y)≫H(f≫g) ≅ X≫(Y≫H(f≫g))`
`≅ X≫(Y≫(Hf≫Hg))` via `H.mapComp`,
`≅ X≫((Y≫Hf)≫Hg)` via `α_`,
`≅ X≫((Gf≫η₂(b₂))≫Hg)` via `(η₂.naturality f₁).symm`,
`≅ X≫(Gf≫(η₂(b₂)≫Hg))` via `α_`,
`≅ (X≫Gf)≫(η₂(b₂)≫Hg)` via `α_.symm`.

This is the economical form using whiskered isomorphisms.
-/
def evalMapComp {a b c : Pseudofunctor B C × B} (f : a ⟶ b) (g : b ⟶ c) :
    evalMap (f ≫ g) ≅ evalMap f ≫ evalMap g :=
  let X := f.1.app a.2
  let Y := g.1.app a.2
  let Hf := c.1.map f.2
  let Hg := c.1.map g.2
  let Gf := b.1.map f.2
  let Zfg := c.1.map (f.2 ≫ g.2)
  (α_ X Y Zfg) ≪≫
    (whiskerLeftIso X (whiskerLeftIso Y (c.1.mapComp f.2 g.2))) ≪≫
    (whiskerLeftIso X (α_ Y Hf Hg).symm) ≪≫
    (whiskerLeftIso X (whiskerRightIso (g.1.naturality f.2).symm Hg)) ≪≫
    (whiskerLeftIso X (α_ Gf (g.1.app b.2) Hg)) ≪≫
    (α_ X Gf (g.1.app b.2 ≫ Hg)).symm

/-- Evaluation preserves identity 2-morphisms. -/
theorem eval_map₂_id_law : ∀ {a b : Pseudofunctor B C × B} (f : a ⟶ b),
    evalMap₂ (𝟙 f) = 𝟙 (evalMap f) := by
  intro a b f
  dsimp only [evalObj, evalMap, evalMap₂]
  have hΓ : ((𝟙 f.1 : f.1 ⟶ f.1).as.app a.2) = 𝟙 (f.1.app a.2) := rfl
  have hσ : b.1.map₂ (𝟙 f.2 : f.2 ⟶ f.2) = 𝟙 (b.1.map f.2) :=
    b.1.toPrelaxFunctor.map₂_id f.2
  change ((𝟙 f.1 : f.1 ⟶ f.1).as.app a.2 ▷ b.1.map f.2) ≫
    (f.1.app a.2 ◁ b.1.map₂ (𝟙 f.2)) = 𝟙 (f.1.app a.2 ≫ b.1.map f.2)
  rw [hΓ, hσ]
  simp

/-- Evaluation preserves composite 2-morphisms. -/
theorem eval_map₂_comp_law : ∀ {a b : Pseudofunctor B C × B} {f g h : a ⟶ b}
    (α : f ⟶ g) (β : g ⟶ h),
    evalMap₂ (α ≫ β) = evalMap₂ α ≫ evalMap₂ β := by
  intro a b f g h α β
  dsimp only [evalObj, evalMap, evalMap₂]
  change ((α.1 ≫ β.1).as.app a.2 ▷ b.1.map f.2) ≫ (h.1.app a.2 ◁ b.1.map₂ (α.2 ≫ β.2)) =
    ((α.1.as.app a.2 ▷ b.1.map f.2) ≫ (g.1.app a.2 ◁ b.1.map₂ α.2)) ≫
      ((β.1.as.app a.2 ▷ b.1.map g.2) ≫ (h.1.app a.2 ◁ b.1.map₂ β.2))
  have hg : b.1.map₂ (α.2 ≫ β.2) = b.1.map₂ α.2 ≫ b.1.map₂ β.2 := by
    rw [← b.1.toPrelaxFunctor.map₂_comp]
  have hmod : (α.1 ≫ β.1).as.app a.2 = α.1.as.app a.2 ≫ β.1.as.app a.2 := rfl
  calc
    ((α.1 ≫ β.1).as.app a.2 ▷ b.1.map f.2) ≫ (h.1.app a.2 ◁ b.1.map₂ (α.2 ≫ β.2))
      = ((α.1.as.app a.2 ≫ β.1.as.app a.2) ▷ b.1.map f.2) ≫
        (h.1.app a.2 ◁ (b.1.map₂ α.2 ≫ b.1.map₂ β.2)) := by
          simp only [hmod, hg]
    _ = (α.1.as.app a.2 ▷ b.1.map f.2 ≫ β.1.as.app a.2 ▷ b.1.map f.2) ≫
        (h.1.app a.2 ◁ b.1.map₂ α.2 ≫ h.1.app a.2 ◁ b.1.map₂ β.2) := by
          simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    _ = (α.1.as.app a.2 ▷ b.1.map f.2) ≫
        (β.1.as.app a.2 ▷ b.1.map f.2 ≫ h.1.app a.2 ◁ b.1.map₂ α.2) ≫
        (h.1.app a.2 ◁ b.1.map₂ β.2) := by
          simp only [Category.assoc]
    _ = (α.1.as.app a.2 ▷ b.1.map f.2) ≫
        (g.1.app a.2 ◁ b.1.map₂ α.2 ≫ β.1.as.app a.2 ▷ b.1.map g.2) ≫
        (h.1.app a.2 ◁ b.1.map₂ β.2) := by
          rw [Bicategory.whisker_exchange]
    _ = ((α.1.as.app a.2 ▷ b.1.map f.2) ≫ (g.1.app a.2 ◁ b.1.map₂ α.2)) ≫
        ((β.1.as.app a.2 ▷ b.1.map g.2) ≫ (h.1.app a.2 ◁ b.1.map₂ β.2)) := by
          simp only [Category.assoc]

/-- Evaluation preserves whiskering on the left. -/
theorem eval_map₂_whisker_left_law : ∀ {a b c : Pseudofunctor B C × B}
    (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h),
    evalMap₂ (f ◁ η) = (evalMapComp f g).hom ≫ evalMap f ◁ evalMap₂ η ≫ (evalMapComp f h).inv := by
  intro a b c f g h η
  dsimp only [evalMap, evalMap₂, evalMapId, evalMapComp,
    Bicategory.Prod.comp_fst, Bicategory.Prod.comp_snd,
    Bicategory.Prod.whiskerLeft_fst, Bicategory.Prod.whiskerLeft_snd,
    StrongTrans.comp_app]
  simp only [StrongTrans.whiskerLeft_as_app, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom,
    Bicategory.whiskerLeft_comp, Category.assoc]
  rw [c.1.map₂_whisker_left f.2 η.2]
  simp only [Bicategory.whiskerLeft_comp]
  have hΓ : η.1.as.app a.2 ▷ c.1.map f.2 ≫ (h.1.naturality f.2).inv =
    (g.1.naturality f.2).inv ≫ b.1.map f.2 ◁ η.1.as.app b.2 :=
    StrongTrans.Modification.naturality_inv η.1.as f.2
  bicat_rewrite using hΓ normalizing [Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc, Bicategory.whisker_exchange]
  bicat_normalize [Bicategory.whisker_exchange]

/-- Evaluation preserves whiskering on the right. -/
theorem eval_map₂_whisker_right_law : ∀ {a b c : Pseudofunctor B C × B}
    {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c),
    evalMap₂ (η ▷ h) = (evalMapComp f h).hom ≫ evalMap₂ η ▷ evalMap h ≫ (evalMapComp g h).inv := by
  intro a b c f g η h
  dsimp only [evalMap, evalMap₂, evalMapId, evalMapComp,
    Bicategory.Prod.comp_fst, Bicategory.Prod.comp_snd,
    Bicategory.Prod.whiskerRight_fst, Bicategory.Prod.whiskerRight_snd,
    StrongTrans.comp_app]
  simp only [StrongTrans.whiskerRight_as_app, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom,
    Bicategory.comp_whiskerRight, Category.assoc]
  rw [c.1.map₂_whisker_right η.2 h.2]
  simp only [Bicategory.whiskerLeft_comp]
  have hNat := h.1.naturality_naturality η.2
  bicat_rewrite using hNat normalizing [Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc, Bicategory.whisker_exchange]
  bicat_normalize [Bicategory.whisker_exchange]

/-- Evaluation preserves associator 2-cells. -/
theorem eval_map₂_associator_law : ∀ {a b c d : Pseudofunctor B C × B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    evalMap₂ (α_ f g h).hom = (evalMapComp (f ≫ g) h).hom ≫ (evalMapComp f g).hom ▷ evalMap h ≫
      (α_ (evalMap f) (evalMap g) (evalMap h)).hom ≫ evalMap f ◁ (evalMapComp g h).inv ≫
      (evalMapComp f (g ≫ h)).inv := by
  intro a b c d f g h
  dsimp only [evalMap, evalMap₂, evalMapId, evalMapComp,
    Bicategory.Prod.comp_fst, Bicategory.Prod.comp_snd,
    Bicategory.Prod.associator_hom_fst, Bicategory.Prod.associator_hom_snd,
    StrongTrans.comp_app]
  simp only [StrongTrans.associator_hom_as_app, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_inv,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [d.1.map₂_associator f.2 g.2 h.2]
  simp only [Bicategory.whiskerLeft_comp]
  have hComp := StrongTrans.naturality_comp_inv h.1 f.2 g.2
  have hGH := StrongTrans.categoryStruct_comp_naturality_hom g.1 h.1 f.2
  bicat_rewrite using hComp normalizing [Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc, Bicategory.whisker_exchange]
  bicat_rewrite using hGH normalizing [Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc, Bicategory.whisker_exchange]
  bicat_normalize [StrongTrans.categoryStruct_comp_naturality_inv]

/-- Evaluation preserves left unitor 2-cells. -/
theorem eval_map₂_left_unitor_law :
    ∀ {a b : Pseudofunctor B C × B} (f : a ⟶ b),
      evalMap₂ (λ_ f).hom =
        (evalMapComp (𝟙 a) f).hom ≫ (evalMapId a).hom ▷ evalMap f ≫ (λ_ (evalMap f)).hom := by
  intro a b f
  dsimp only [evalMap, evalMap₂, evalMapId, evalMapComp,
    Bicategory.Prod.id_eq, Bicategory.Prod.comp_fst, Bicategory.Prod.comp_snd,
    Bicategory.Prod.leftUnitor_hom_fst, Bicategory.Prod.leftUnitor_hom_snd,
    StrongTrans.comp_app, CategoryStruct.id, StrongTrans.categoryStruct, StrongTrans.id]
  simp only [StrongTrans.leftUnitor_hom_as_app, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom,
    Bicategory.comp_whiskerRight, Category.assoc]
  rw [b.1.map₂_left_unitor f.2]
  simp only [Bicategory.whiskerLeft_comp]
  have hId := f.1.naturality_id a.2
  bicat_rewrite using hId normalizing [StrongTrans.categoryStruct_id_app,
    StrongTrans.categoryStruct_id_naturality_inv, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc, Bicategory.whisker_exchange]
  bicat_normalize [StrongTrans.categoryStruct_id_app,
    StrongTrans.categoryStruct_id_naturality_inv, Bicategory.whisker_exchange]

/-- Evaluation preserves right unitor 2-cells. -/
theorem eval_map₂_right_unitor_law :
    ∀ {a b : Pseudofunctor B C × B} (f : a ⟶ b),
      evalMap₂ (ρ_ f).hom =
        (evalMapComp f (𝟙 b)).hom ≫ evalMap f ◁ (evalMapId b).hom ≫ (ρ_ (evalMap f)).hom := by
  intro a b f
  dsimp only [evalMap, evalMap₂, evalMapId, evalMapComp,
    Bicategory.Prod.id_eq, Bicategory.Prod.comp_fst, Bicategory.Prod.comp_snd,
    Bicategory.Prod.rightUnitor_hom_fst, Bicategory.Prod.rightUnitor_hom_snd,
    StrongTrans.comp_app, CategoryStruct.id, StrongTrans.categoryStruct, StrongTrans.id]
  simp only [StrongTrans.rightUnitor_hom_as_app, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [b.1.map₂_right_unitor f.2]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc, Pseudofunctor.mapComp_id_right_hom]
  bicategory

/-- The evaluation pseudofunctor `(Pseudofunctor B C × B) ⥤ᵖ C`.

Uses convention `η.app b ≫ G.map f`.  All coherence is discharged
from product bicategory component lemmas, strong-transformation
naturality `naturality_comp`/`naturality_naturality`, `Map2Iso`
iso forms, and bicategorical `whisker_exchange`/`bicat_normalize` coherence.
-/
def eval : (Pseudofunctor B C × B) ⥤ᵖ C where
  obj := evalObj
  map := evalMap
  map₂ := evalMap₂
  map₂_id := eval_map₂_id_law
  map₂_comp := eval_map₂_comp_law
  mapId := evalMapId
  mapComp := evalMapComp
  map₂_whisker_left := eval_map₂_whisker_left_law
  map₂_whisker_right := eval_map₂_whisker_right_law
  map₂_associator := eval_map₂_associator_law
  map₂_left_unitor := eval_map₂_left_unitor_law
  map₂_right_unitor := eval_map₂_right_unitor_law

/-! ### Stable projection lemmas for `eval`. -/

@[simp]
theorem eval_obj (p : Pseudofunctor B C × B) : eval.obj p = p.1.obj p.2 :=
  rfl

@[simp]
theorem eval_map {a b : Pseudofunctor B C × B} (f : a ⟶ b) :
    eval.map f = (f.1.app a.2) ≫ b.1.map f.2 :=
  rfl

@[simp]
theorem eval_map₂ {a b : Pseudofunctor B C × B} {f g : a ⟶ b} (α : f ⟶ g) :
    eval.map₂ α = (α.1.as.app a.2 ▷ b.1.map f.2) ≫ (g.1.app a.2 ◁ b.1.map₂ α.2) :=
  rfl

@[simp]
theorem eval_mapId_hom (a : Pseudofunctor B C × B) :
    (eval.mapId a).hom = (evalMapId a).hom :=
  rfl

@[simp]
theorem eval_mapId_inv (a : Pseudofunctor B C × B) :
    (eval.mapId a).inv = (evalMapId a).inv :=
  rfl

@[simp]
theorem eval_mapComp_hom {a b c : Pseudofunctor B C × B} (f : a ⟶ b) (g : b ⟶ c) :
    (eval.mapComp f g).hom = (evalMapComp f g).hom :=
  rfl

@[simp]
theorem eval_mapComp_inv {a b c : Pseudofunctor B C × B} (f : a ⟶ b) (g : b ⟶ c) :
    (eval.mapComp f g).inv = (evalMapComp f g).inv :=
  rfl

end Pseudofunctor

namespace Pseudofunctor

universe w₃ v₃ u₃

variable {A : Type u₃} [Bicategory.{w₃, v₃} A]

/-- Uncurrying: for `H : A ⥤ᵖ (Pseudofunctor B C)`,
`uncurry H := (prodMap H (id B)).comp eval : A × B ⥤ᵖ C`. -/
abbrev uncurry (H : A ⥤ᵖ (Pseudofunctor B C)) :
    A × B ⥤ᵖ C :=
  (prodMap H (Pseudofunctor.id B)).comp eval

@[simp]
theorem uncurry_obj (H : A ⥤ᵖ (Pseudofunctor B C)) (p : A × B) :
    (uncurry H).obj p = (H.obj p.1).obj p.2 :=
  rfl

@[simp]
theorem uncurry_map {H : A ⥤ᵖ (Pseudofunctor B C)} {a b : A × B} (f : a ⟶ b) :
    (uncurry H).map f = (H.map f.1).app a.2 ≫ (H.obj b.1).map f.2 :=
  rfl

@[simp]
theorem uncurry_map₂ {H : A ⥤ᵖ (Pseudofunctor B C)} {a b : A × B}
    {f g : a ⟶ b} (α : f ⟶ g) :
    (uncurry H).map₂ α =
      ((H.map₂ α.1).as.app a.2 ▷ (H.obj b.1).map f.2) ≫
      ((H.map g.1).app a.2 ◁ (H.obj b.1).map₂ α.2) :=
  rfl

@[simp]
theorem uncurry_mapId_hom (H : A ⥤ᵖ (Pseudofunctor B C)) (a : A × B) :
    ((uncurry H).mapId a).hom =
      eval.map₂ ((prodMap H (Pseudofunctor.id B)).mapId a).hom ≫
        (eval.mapId ((prodMap H (Pseudofunctor.id B)).obj a)).hom :=
  rfl

@[simp]
theorem uncurry_mapId_inv (H : A ⥤ᵖ (Pseudofunctor B C)) (a : A × B) :
    ((uncurry H).mapId a).inv =
      (eval.mapId ((prodMap H (Pseudofunctor.id B)).obj a)).inv ≫
        eval.map₂ ((prodMap H (Pseudofunctor.id B)).mapId a).inv :=
  rfl

@[simp]
theorem uncurry_mapComp_hom {H : A ⥤ᵖ (Pseudofunctor B C)} {a b c : A × B}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((uncurry H).mapComp f g).hom =
      eval.map₂ ((prodMap H (Pseudofunctor.id B)).mapComp f g).hom ≫
        (eval.mapComp ((prodMap H (Pseudofunctor.id B)).map f)
          ((prodMap H (Pseudofunctor.id B)).map g)).hom :=
  rfl

@[simp]
theorem uncurry_mapComp_inv {H : A ⥤ᵖ (Pseudofunctor B C)} {a b c : A × B}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((uncurry H).mapComp f g).inv =
      (eval.mapComp ((prodMap H (Pseudofunctor.id B)).map f)
        ((prodMap H (Pseudofunctor.id B)).map g)).inv ≫
        eval.map₂ ((prodMap H (Pseudofunctor.id B)).mapComp f g).inv :=
  rfl

end Pseudofunctor

end CategoryTheory
