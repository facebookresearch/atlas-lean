/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Left
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Interchange

import MathlibExt.CategoryTheory.Bicategory.Normalize.Structural
import MathlibExt.CategoryTheory.Bicategory.Normalize.Using

/-!
# Pseudofunctorial composition at independent bicategory universe levels

The Bicat composition construction is generalized to three
unbundled bicategories. Every original hcomp/hcompMod value, weak mapId/mapComp
cap and all seven compositor factors are retained. The proof bodies are reused
from Bicat.Basic; the domain uses the general product bicategory so no equality
or padding of the three input universe triples is required.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.Composition

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB wC vC uC

/-- The original native functor bicategory objects at arbitrary independent levels. -/
abbrev Hom (A : Type uA) [Bicategory.{wA, vA} A]
    (B : Type uB) [Bicategory.{wB, vB} B] := A ⥤ᵖ B

section Comp

variable (A : Type uA) [Bicategory.{wA, vA} A]
  (B : Type uB) [Bicategory.{wB, vB} B]
  (C : Type uC) [Bicategory.{wC, vC} C]

/-- Composition uses the general bicategory product, retaining the independent
universe levels of `Hom A B` and `Hom B C`. -/
local instance compProdBicat : Bicategory (Hom A B × Hom B C) :=
  Bicategory.prod (Hom A B) (Hom B C)

/-- Composition on objects: diagrammatic `(F, G) ↦ F.comp G`. -/
@[simp]
def compObj (p : Hom A B × Hom B C) : Hom A C :=
  p.1.comp p.2

/-- Composition on 1-cells: the right-first horizontal composite `hcomp`,
with explicit per-factor components. -/
@[simp]
def compMap {F F' : Hom A B} {G G' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G') :
    compObj A B C (F, G) ⟶ compObj A B C (F', G') :=
  hcomp η θ

/-- Composition on 2-cells: the horizontal composite `hcompMod`,
with explicit per-factor components. -/
@[simp]
def compMap₂ {F F' : Hom A B} {G G' : Hom B C}
    {η η' : F ⟶ F'} {θ θ' : G ⟶ G'}
    (Γ : η ⟶ η') (Δ : θ ⟶ θ') :
    compMap A B C η θ ⟶ compMap A B C η' θ' :=
  hcompMod Γ Δ

/-- Unit comparison: right unitor after `pfWhiskerRightOne`.

`compMap (𝟙 F) (𝟙 G)` is definitionally
`pfWhiskerRight (𝟙 F) G ≫ 𝟙 (F.comp G)` (via `hcomp`
and the `rfl` lemma `pfWhiskerLeft_one`), so the
right unitor followed by `pfWhiskerRightOne` has the required type. -/
def compMapId (F : Hom A B) (G : Hom B C) :
    compMap A B C (𝟙 F) (𝟙 G) ≅ 𝟙 (compObj A B C (F, G)) := by
  change (pfWhiskerRight (𝟙 F) G ≫ 𝟙 (F.comp G)) ≅ 𝟙 (F.comp G)
  exact (ρ_ _) ≪≫ pfWhiskerRightOne F G

/-- Compositor at an object: reassociate via `G.mapComp`, then swap the
middle pair with the naturality isomorphism of `θ`, then reassociate.
This is the `evalMapComp` pasting shape with the outer pseudofunctor
applications kept. -/
def compMapCompApp {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G') (η' : F' ⟶ F'') (θ' : G' ⟶ G'')
    (a : A) :
    ((G : B ⥤ᵖ C).map
        ((η : (F : A ⥤ᵖ B) ⟶ (F' : A ⥤ᵖ B)).app a ≫
          (η' : (F' : A ⥤ᵖ B) ⟶ (F'' : A ⥤ᵖ B)).app a) ≫
        ((θ : (G : B ⥤ᵖ C) ⟶ (G' : B ⥤ᵖ C)).app
            ((F'' : A ⥤ᵖ B).obj a) ≫
          (θ' : (G' : B ⥤ᵖ C) ⟶ (G'' : B ⥤ᵖ C)).app
            ((F'' : A ⥤ᵖ B).obj a))) ≅
      ((((G : B ⥤ᵖ C).map
            ((η : (F : A ⥤ᵖ B) ⟶ (F' : A ⥤ᵖ B)).app a)) ≫
          (θ : (G : B ⥤ᵖ C) ⟶ (G' : B ⥤ᵖ C)).app
            ((F' : A ⥤ᵖ B).obj a)) ≫
        (((G' : B ⥤ᵖ C).map
            ((η' : (F' : A ⥤ᵖ B) ⟶ (F'' : A ⥤ᵖ B)).app a)) ≫
          (θ' : (G' : B ⥤ᵖ C) ⟶ (G'' : B ⥤ᵖ C)).app
            ((F'' : A ⥤ᵖ B).obj a))) :=
  whiskerRightIso (G.mapComp (η.app a) (η'.app a))
      ((θ.app ((F'' : A ⥤ᵖ B).obj a)) ≫
        (θ' : (G' : B ⥤ᵖ C) ⟶ (G'' : B ⥤ᵖ C)).app
          ((F'' : A ⥤ᵖ B).obj a)) ≪≫
    (α_ _ _ _) ≪≫
    whiskerLeftIso (G.map (η.app a)) (α_ _ _ _).symm ≪≫
    whiskerLeftIso (G.map (η.app a))
      (whiskerRightIso (θ.naturality (η'.app a))
        ((θ' : (G' : B ⥤ᵖ C) ⟶ (G'' : B ⥤ᵖ C)).app
          ((F'' : A ⥤ᵖ B).obj a))) ≪≫
    (α_ _ _ _).symm ≪≫
    (whiskerRightIso
        (α_ (G.map (η.app a))
          ((θ : (G : B ⥤ᵖ C) ⟶ (G' : B ⥤ᵖ C)).app
            ((F' : A ⥤ᵖ B).obj a))
          ((G' : B ⥤ᵖ C).map
            ((η' : (F' : A ⥤ᵖ B) ⟶ (F'' : A ⥤ᵖ B)).app a)))
      ((θ' : (G' : B ⥤ᵖ C) ⟶ (G'' : B ⥤ᵖ C)).app
        ((F'' : A ⥤ᵖ B).obj a))).symm ≪≫
    (α_ ((G.map (η.app a)) ≫
          (θ : (G : B ⥤ᵖ C) ⟶ (G' : B ⥤ᵖ C)).app
            ((F' : A ⥤ᵖ B).obj a))
        ((G' : B ⥤ᵖ C).map
          ((η' : (F' : A ⥤ᵖ B) ⟶ (F'' : A ⥤ᵖ B)).app a))
        ((θ' : (G' : B ⥤ᵖ C) ⟶ (G'' : B ⥤ᵖ C)).app
          ((F'' : A ⥤ᵖ B).obj a)))

/-- Compositor: `compMap (η ≫ η') (θ ≫ θ') ≅ compMap η θ ≫ compMap η' θ'`,
as the composite of existing coherent `StrongTrans` Isos so naturality is
inherited. The seven factors have the same components as `compMapCompApp`. -/
def compMapComp {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G') (η' : F' ⟶ F'') (θ' : G' ⟶ G'') :
    compMap A B C (η ≫ η') (θ ≫ θ') ≅
      compMap A B C η θ ≫ compMap A B C η' θ' := by
  change
    (pfWhiskerRight (η ≫ η') G ≫ pfWhiskerLeft F'' (θ ≫ θ')) ≅
      (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ≫
        (pfWhiskerRight η' G' ≫ pfWhiskerLeft F'' θ')
  exact
    whiskerRightIso
        (pfWhiskerRightVcomp (η := η) (η' := η') (H := G))
        (pfWhiskerLeft F'' (θ ≫ θ')) ≪≫
      α_ (pfWhiskerRight η G) (pfWhiskerRight η' G)
          (pfWhiskerLeft F'' (θ ≫ θ')) ≪≫
      whiskerLeftIso (pfWhiskerRight η G)
          (α_ (pfWhiskerRight η' G) (pfWhiskerLeft F'' θ)
            (pfWhiskerLeft F'' θ')).symm ≪≫
      whiskerLeftIso (pfWhiskerRight η G)
        (whiskerRightIso (interchanger η' θ) (pfWhiskerLeft F'' θ')) ≪≫
      (α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ ≫ pfWhiskerRight η' G')
          (pfWhiskerLeft F'' θ')).symm ≪≫
      (whiskerRightIso
        (α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
          (pfWhiskerRight η' G'))
        (pfWhiskerLeft F'' θ')).symm ≪≫
      α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) (pfWhiskerRight η' G')
        (pfWhiskerLeft F'' θ')

/-- Compositor forward component at an object, before `Composition.comp` assembly.
Used inside the coherence proofs below to avoid a forward reference cycle. -/
@[simp]
theorem compMapComp_hom_app {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G') (η' : F' ⟶ F'') (θ' : G' ⟶ G'')
    (a : A) :
    (compMapComp A B C η θ η' θ').hom.as.app a =
      (compMapCompApp A B C η θ η' θ' a).hom :=
  rfl

/-- Compositor inverse component at an object, before `Composition.comp` assembly. -/
@[simp]
theorem compMapComp_inv_app {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G') (η' : F' ⟶ F'') (θ' : G' ⟶ G'')
    (a : A) :
    (compMapComp A B C η θ η' θ').inv.as.app a =
      (compMapCompApp A B C η θ η' θ' a).inv :=
  rfl

/-- Composition preserves identity 2-cells, from `hcompMod_id`. -/
private theorem compMap₂IdLaw {F F' : Hom A B} {G G' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G') :
    compMap₂ A B C (𝟙 η) (𝟙 θ) = 𝟙 (compMap A B C η θ) :=
  hcompMod_id η θ

/-- Composition preserves composite 2-cells, from `hcompMod_comp`. -/
private theorem compMap₂CompLaw {F F' : Hom A B} {G G' : Hom B C}
    {η η' η'' : F ⟶ F'} {θ θ' θ'' : G ⟶ G'}
    (Γ : η ⟶ η') (Γ' : η' ⟶ η'') (Δ : θ ⟶ θ') (Δ' : θ' ⟶ θ'') :
    compMap₂ A B C (Γ ≫ Γ') (Δ ≫ Δ') =
      compMap₂ A B C Γ Δ ≫ compMap₂ A B C Γ' Δ' :=
  hcompMod_comp Γ Γ' Δ Δ'

/-- Naturality of `pfWhiskerRightVcomp` on the right. -/
private theorem pfWhiskerRightVcomp_nat_right {F F' F'' : Hom A B} (η : F ⟶ F')
    {η₁ η₂ : F' ⟶ F''} (Γ : η₁ ⟶ η₂) (G : Hom B C) :
    pfWhiskerRightMod G (η ◁ Γ) ≫
        (pfWhiskerRightVcomp (η := η) (η' := η₂) (H := G)).hom =
      (pfWhiskerRightVcomp (η := η) (η' := η₁) (H := G)).hom ≫
        pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ := by
  ext a
  change G.map₂ (η.app a ◁ Γ.as.app a) ≫ (G.mapComp (η.app a) (η₂.app a)).hom =
    (G.mapComp (η.app a) (η₁.app a)).hom ≫ G.map (η.app a) ◁ G.map₂ (Γ.as.app a)
  exact G.toOplax.mapComp_naturality_right (η.app a) (Γ.as.app a)

/-- Naturality of `pfWhiskerRightVcomp` on the left (first-argument
vertical-composition naturality for the right-whiskered component).

First-argument mirror of `pfWhiskerRightVcomp_nat_right`: the modification
varies in the left vcomp factor (`Γ ▷ η'`) with the right factor fixed.
The `change` pins the component form with all `mapComp`
conjugations/endpoints explicit; the close is
`G.toOplax.mapComp_naturality_left`. This supplies the first-argument naturality step for
`compMapComp_nat_right`, rather than the both-varying interchanger equation. -/
private theorem pfWhiskerRightVcomp_nat_left {F F' F'' : Hom A B}
    {η₁ η₂ : F ⟶ F'} (Γ : η₁ ⟶ η₂) (η' : F' ⟶ F'') (G : Hom B C) :
    pfWhiskerRightMod G (Γ ▷ η') ≫
        (pfWhiskerRightVcomp (η := η₂) (η' := η') (H := G)).hom =
      (pfWhiskerRightVcomp (η := η₁) (η' := η') (H := G)).hom ≫
        pfWhiskerRightMod G Γ ▷ pfWhiskerRight η' G := by
  ext a
  change G.map₂ (Γ.as.app a ▷ η'.app a) ≫ (G.mapComp (η₂.app a) (η'.app a)).hom =
    (G.mapComp (η₁.app a) (η'.app a)).hom ≫ G.map₂ (Γ.as.app a) ▷ G.map (η'.app a)
  exact G.toOplax.mapComp_naturality_left (Γ.as.app a) (η'.app a)

/-- Strict splitting of left-whiskered modification whiskering. -/
private theorem pfWhiskerLeftMod_whiskerLeft (F : Hom A B) {G G' G'' : Hom B C}
    (θ : G ⟶ G') {θ₁ θ₂ : G' ⟶ G''} (Δ : θ₁ ⟶ θ₂) :
    pfWhiskerLeftMod F (θ ◁ Δ) = pfWhiskerLeft F θ ◁ pfWhiskerLeftMod F Δ := by
  ext a
  rfl

/-- Generic precomposition congruence: rewriting the postcomposed factor. -/
private theorem precompose_eq {C : Type*} [Category C] {W X Y : C}
    (p : W ⟶ X) {f g : X ⟶ Y} (h : f = g) : p ≫ f = p ≫ g := by
  rw [h]

/-- Structural Step1 of `compMapComp`: right-whiskered `pfWhiskerRightVcomp`.
Named so the dressed Step1 naturality helper and `compMapCompCore` share one
explicit first factor; it unfolds to the original verbatim first factor. -/
private def compMapCompStep1 {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G') (η' : F' ⟶ F'') (θ' : G' ⟶ G'') :
    pfWhiskerRight (η ≫ η') G ≫ pfWhiskerLeft F'' (θ ≫ θ') ≅
      (pfWhiskerRight η G ≫ pfWhiskerRight η' G) ≫ pfWhiskerLeft F'' (θ ≫ θ') :=
  whiskerRightIso
    (pfWhiskerRightVcomp (η := η) (η' := η') (H := G))
    (pfWhiskerLeft F'' (θ ≫ θ'))

/-- Structural rest of `compMapComp` (Steps 2-7): associator reassociations
framing the dressed interchanger step. Named so `compMapCompCore` is an
explicit `Step1 ≪≫ Rest` pasting. -/
private def compMapCompRest {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G') (η' : F' ⟶ F'') (θ' : G' ⟶ G'') :
    (pfWhiskerRight η G ≫ pfWhiskerRight η' G) ≫ pfWhiskerLeft F'' (θ ≫ θ') ≅
      compMap A B C η θ ≫ compMap A B C η' θ' :=
  α_ (pfWhiskerRight η G) (pfWhiskerRight η' G)
      (pfWhiskerLeft F'' (θ ≫ θ')) ≪≫
    whiskerLeftIso (pfWhiskerRight η G)
        (α_ (pfWhiskerRight η' G) (pfWhiskerLeft F'' θ)
          (pfWhiskerLeft F'' θ')).symm ≪≫
    whiskerLeftIso (pfWhiskerRight η G)
      (whiskerRightIso (interchanger η' θ) (pfWhiskerLeft F'' θ')) ≪≫
    (α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ ≫ pfWhiskerRight η' G')
        (pfWhiskerLeft F'' θ')).symm ≪≫
    (whiskerRightIso
      (α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
        (pfWhiskerRight η' G'))
      (pfWhiskerLeft F'' θ')).symm ≪≫
    α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) (pfWhiskerRight η' G')
      (pfWhiskerLeft F'' θ')

/-- Opaque common prefix of the `hRestCoherence` expansion: the `hPent`
pentagon run `P1 ≫ P2 ≫ P3` followed by the dressed interchanger `P4`.
Stated once so the inner calc and `hLeftFold` lifting never re-elaborate
or WHNF-search through it. -/
private def compMapCompRestNatPrefix {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (η : F ⟶ F') (η₁ : F' ⟶ F'') (θ : G ⟶ G') (θ₁ : G' ⟶ G'') :
    ((pfWhiskerRight η G ≫ pfWhiskerRight η₁ G) ≫
      (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)) ⟶
    ((pfWhiskerRight η G ≫
      (pfWhiskerLeft F' θ ≫ pfWhiskerRight η₁ G')) ≫
      pfWhiskerLeft F'' θ₁) :=
  (α_ (pfWhiskerRight η G) (pfWhiskerRight η₁ G)
      (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)).hom ≫
    pfWhiskerRight η G ◁
      (α_ (pfWhiskerRight η₁ G) (pfWhiskerLeft F'' θ)
        (pfWhiskerLeft F'' θ₁)).inv ≫
    (α_ (pfWhiskerRight η G)
        (pfWhiskerRight η₁ G ≫ pfWhiskerLeft F'' θ)
        (pfWhiskerLeft F'' θ₁)).inv ≫
    (pfWhiskerRight η G ◁ (interchanger η₁ θ).hom) ▷
      pfWhiskerLeft F'' θ₁

private theorem compMapCompRestNatPrefix_eq {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (η : F ⟶ F') (η₁ : F' ⟶ F'') (θ : G ⟶ G') (θ₁ : G' ⟶ G'') :
    (α_ (pfWhiskerRight η G) (pfWhiskerRight η₁ G)
        (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)).hom ≫
      pfWhiskerRight η G ◁
        (α_ (pfWhiskerRight η₁ G) (pfWhiskerLeft F'' θ)
          (pfWhiskerLeft F'' θ₁)).inv ≫
      (α_ (pfWhiskerRight η G)
          (pfWhiskerRight η₁ G ≫ pfWhiskerLeft F'' θ)
          (pfWhiskerLeft F'' θ₁)).inv ≫
      (pfWhiskerRight η G ◁ (interchanger η₁ θ).hom) ▷
        pfWhiskerLeft F'' θ₁ =
      compMapCompRestNatPrefix A B C η η₁ θ θ₁ := rfl

/-- Left-associated fold of the opaque prefix: the exact occurrence shape in
the post-`hPent` target is `(((P1 ≫ P2) ≫ P3) ≫ P4)`, while
`compMapCompRestNatPrefix_eq` states the right-associated expansion. -/
private theorem compMapCompRestNatPrefix_fold {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (η : F ⟶ F') (η₁ : F' ⟶ F'') (θ : G ⟶ G') (θ₁ : G' ⟶ G'') :
    (((α_ (pfWhiskerRight η G) (pfWhiskerRight η₁ G)
        (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)).hom ≫
      pfWhiskerRight η G ◁
        (α_ (pfWhiskerRight η₁ G) (pfWhiskerLeft F'' θ)
          (pfWhiskerLeft F'' θ₁)).inv) ≫
      (α_ (pfWhiskerRight η G)
          (pfWhiskerRight η₁ G ≫ pfWhiskerLeft F'' θ)
          (pfWhiskerLeft F'' θ₁)).inv) ≫
      (pfWhiskerRight η G ◁ (interchanger η₁ θ).hom) ▷
        pfWhiskerLeft F'' θ₁ =
      compMapCompRestNatPrefix A B C η η₁ θ θ₁ := by
  simpa only [Category.assoc] using compMapCompRestNatPrefix_eq A B C η η₁ θ θ₁

/-- Tail-parametric fold of the opaque prefix: the post-`hPent` goal carries
the four prefix factors right-associated into a nonempty tail, as
`(P1 ≫ P2) ≫ P3 ≫ P4 ≫ tail`, so the closed `compMapCompRestNatPrefix_fold`
is not a syntactic subterm. Postcomposing the closed fold with `tail` and
reassociating closes the goal without unfolding the opaque prefix. -/
private theorem compMapCompRestNatPrefix_fold_tail {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (η : F ⟶ F') (η₁ : F' ⟶ F'') (θ : G ⟶ G') (θ₁ : G' ⟶ G'')
    {X} (tail : ((pfWhiskerRight η G ≫
      (pfWhiskerLeft F' θ ≫ pfWhiskerRight η₁ G')) ≫
      pfWhiskerLeft F'' θ₁) ⟶ X) :
    (((α_ (pfWhiskerRight η G) (pfWhiskerRight η₁ G)
        (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)).hom ≫
      pfWhiskerRight η G ◁
        (α_ (pfWhiskerRight η₁ G) (pfWhiskerLeft F'' θ)
          (pfWhiskerLeft F'' θ₁)).inv) ≫
      (α_ (pfWhiskerRight η G)
          (pfWhiskerRight η₁ G ≫ pfWhiskerLeft F'' θ)
          (pfWhiskerLeft F'' θ₁)).inv ≫
      (pfWhiskerRight η G ◁ (interchanger η₁ θ).hom) ▷
        pfWhiskerLeft F'' θ₁ ≫
      tail) =
      compMapCompRestNatPrefix A B C η η₁ θ θ₁ ≫ tail := by
  have h := congrArg (· ≫ tail)
    (compMapCompRestNatPrefix_fold A B C η η₁ θ θ₁)
  simpa only [Category.assoc] using h

/-- Fully right-associated tail fold of the opaque prefix: the second occurrence
spells `P1 ≫ P2 ≫ P3 ≫ P4 ≫ tail`, so the left-associated
`compMapCompRestNatPrefix_fold_tail` is not a syntactic subterm. Postcomposing
the original `compMapCompRestNatPrefix_eq` (not the left fold) with `tail` and
reassociating closes the goal without unfolding the opaque prefix. -/
private theorem compMapCompRestNatPrefix_fold_tail_right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (η : F ⟶ F') (η₁ : F' ⟶ F'') (θ : G ⟶ G') (θ₁ : G' ⟶ G'')
    {X} (tail : ((pfWhiskerRight η G ≫
      (pfWhiskerLeft F' θ ≫ pfWhiskerRight η₁ G')) ≫
      pfWhiskerLeft F'' θ₁) ⟶ X) :
    ((α_ (pfWhiskerRight η G) (pfWhiskerRight η₁ G)
        (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)).hom ≫
      pfWhiskerRight η G ◁
        (α_ (pfWhiskerRight η₁ G) (pfWhiskerLeft F'' θ)
          (pfWhiskerLeft F'' θ₁)).inv ≫
      (α_ (pfWhiskerRight η G)
          (pfWhiskerRight η₁ G ≫ pfWhiskerLeft F'' θ)
          (pfWhiskerLeft F'' θ₁)).inv ≫
      (pfWhiskerRight η G ◁ (interchanger η₁ θ).hom) ▷
        pfWhiskerLeft F'' θ₁ ≫
      tail) =
      compMapCompRestNatPrefix A B C η η₁ θ θ₁ ≫ tail := by
  have h := congrArg (· ≫ tail)
    (compMapCompRestNatPrefix_eq A B C η η₁ θ θ₁)
  simpa only [Category.assoc] using h

attribute [irreducible] compMapCompRestNatPrefix

/-- Dressed Step1 naturality: `hcompMod` contributes `(A ▷ P₁) ≫ (R₂ ◁ D)`
while the compositor first factor is `(V₂.hom ▷ P₂)`, so raw
`pfWhiskerRightVcomp_nat_right` is not contiguous (`Δ` changes `P₁` to `P₂`
between them). Exchange moves `D` past so the `hV` run
`(A ≫ V₂.hom) ▷ P₂` is contiguous inside this helper. Derived from
`pfWhiskerRightVcomp_nat_right`, `pfWhiskerLeftMod_whiskerLeft`,
`Bicategory.whisker_exchange`, associativity (`Category.assoc`), and
`bicategory`. -/
private theorem compMapCompStep1_nat_dressed {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G')
    {η₁ η₂ : F' ⟶ F''} {θ₁ θ₂ : G' ⟶ G''}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) :
    (pfWhiskerRightMod G (η ◁ Γ) ▷ pfWhiskerLeft F'' (θ ≫ θ₁)) ≫
      (pfWhiskerRight (η ≫ η₂) G ◁ pfWhiskerLeftMod F'' (θ ◁ Δ)) ≫
      ((pfWhiskerRightVcomp (η := η) (η' := η₂) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ ≫ θ₂)) =
    ((pfWhiskerRightVcomp (η := η) (η' := η₁) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ ≫ θ₁)) ≫
      ((pfWhiskerRight η G ≫ pfWhiskerRight η₁ G) ◁
        pfWhiskerLeftMod F'' (θ ◁ Δ)) ≫
      ((pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ) ▷
        pfWhiskerLeft F'' (θ ≫ θ₂)) := by
  have hV : pfWhiskerRightMod G (η ◁ Γ) ≫
        (pfWhiskerRightVcomp (η := η) (η' := η₂) (H := G)).hom =
      (pfWhiskerRightVcomp (η := η) (η' := η₁) (H := G)).hom ≫
        pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ :=
    pfWhiskerRightVcomp_nat_right A B C η Γ G
  have hEx1 : (pfWhiskerRightMod G (η ◁ Γ) ▷ pfWhiskerLeft F'' (θ ≫ θ₁)) ≫
        (pfWhiskerRight (η ≫ η₂) G ◁ pfWhiskerLeftMod F'' (θ ◁ Δ)) =
      (pfWhiskerRight (η ≫ η₁) G ◁ pfWhiskerLeftMod F'' (θ ◁ Δ)) ≫
        (pfWhiskerRightMod G (η ◁ Γ) ▷ pfWhiskerLeft F'' (θ ≫ θ₂)) :=
    (Bicategory.whisker_exchange _ _).symm
  have hEx2 : (pfWhiskerRight (η ≫ η₁) G ◁ pfWhiskerLeftMod F'' (θ ◁ Δ)) ≫
        ((pfWhiskerRightVcomp (η := η) (η' := η₁) (H := G)).hom ▷
          pfWhiskerLeft F'' (θ ≫ θ₂)) =
      (((pfWhiskerRightVcomp (η := η) (η' := η₁) (H := G)).hom ▷
          pfWhiskerLeft F'' (θ ≫ θ₁)) ≫
        ((pfWhiskerRight η G ≫ pfWhiskerRight η₁ G) ◁
          pfWhiskerLeftMod F'' (θ ◁ Δ))) :=
    Bicategory.whisker_exchange _ _
  calc (pfWhiskerRightMod G (η ◁ Γ) ▷ pfWhiskerLeft F'' (θ ≫ θ₁)) ≫
          (pfWhiskerRight (η ≫ η₂) G ◁ pfWhiskerLeftMod F'' (θ ◁ Δ)) ≫
          ((pfWhiskerRightVcomp (η := η) (η' := η₂) (H := G)).hom ▷
            pfWhiskerLeft F'' (θ ≫ θ₂))
        = (pfWhiskerRight (η ≫ η₁) G ◁ pfWhiskerLeftMod F'' (θ ◁ Δ)) ≫
          ((pfWhiskerRightMod G (η ◁ Γ) ▷ pfWhiskerLeft F'' (θ ≫ θ₂)) ≫
            ((pfWhiskerRightVcomp (η := η) (η' := η₂) (H := G)).hom ▷
              pfWhiskerLeft F'' (θ ≫ θ₂))) := by
        rw [← Category.assoc, hEx1, Category.assoc]
      _ = (pfWhiskerRight (η ≫ η₁) G ◁ pfWhiskerLeftMod F'' (θ ◁ Δ)) ≫
          (((pfWhiskerRightMod G (η ◁ Γ) ≫
            (pfWhiskerRightVcomp (η := η) (η' := η₂) (H := G)).hom) ▷
              pfWhiskerLeft F'' (θ ≫ θ₂))) := by
        rw [← Bicategory.comp_whiskerRight]
      _ = (pfWhiskerRight (η ≫ η₁) G ◁ pfWhiskerLeftMod F'' (θ ◁ Δ)) ≫
          (((pfWhiskerRightVcomp (η := η) (η' := η₁) (H := G)).hom ≫
            (pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ)) ▷
              pfWhiskerLeft F'' (θ ≫ θ₂)) := by
        rw [hV]
      _ = (pfWhiskerRight (η ≫ η₁) G ◁ pfWhiskerLeftMod F'' (θ ◁ Δ)) ≫
          (((pfWhiskerRightVcomp (η := η) (η' := η₁) (H := G)).hom ▷
              pfWhiskerLeft F'' (θ ≫ θ₂)) ≫
            ((pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ) ▷
              pfWhiskerLeft F'' (θ ≫ θ₂))) := by
        rw [Bicategory.comp_whiskerRight]
      _ = ((pfWhiskerRightVcomp (η := η) (η' := η₁) (H := G)).hom ▷
            pfWhiskerLeft F'' (θ ≫ θ₁)) ≫
          ((pfWhiskerRight η G ≫ pfWhiskerRight η₁ G) ◁
            pfWhiskerLeftMod F'' (θ ◁ Δ)) ≫
          ((pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ) ▷
            pfWhiskerLeft F'' (θ ≫ θ₂)) := by
        rw [← Category.assoc, hEx2, Category.assoc]

/-- Generic dressed square in an arbitrary bicategory: a commuting square
`h : x ≫ v₂ = v₁ ≫ x'` transported under a passive right whisker `d`.
Derived from whisker exchange, `comp_whiskerRight`, `rw [h]`, and assoc. -/
private theorem whiskerRight_square_dressed {X : Type*} [Bicategory X]
    {a b c : X} {f₁ f₂ g₁ g₂ : a ⟶ b} {p₁ p₂ : b ⟶ c}
    {x : f₁ ⟶ f₂} {v₂ : f₂ ⟶ g₂} {v₁ : f₁ ⟶ g₁} {x' : g₁ ⟶ g₂}
    {d : p₁ ⟶ p₂} (h : x ≫ v₂ = v₁ ≫ x') :
    (x ▷ p₁ ≫ f₂ ◁ d) ≫ v₂ ▷ p₂ = v₁ ▷ p₁ ≫ (x' ▷ p₁ ≫ g₂ ◁ d) := by
  have e1 : (x ▷ p₁ ≫ f₂ ◁ d) = (f₁ ◁ d ≫ x ▷ p₂) :=
    (Bicategory.whisker_exchange x d).symm
  have e2 : (x' ▷ p₁ ≫ g₂ ◁ d) = (g₁ ◁ d ≫ x' ▷ p₂) :=
    (Bicategory.whisker_exchange x' d).symm
  calc (x ▷ p₁ ≫ f₂ ◁ d) ≫ v₂ ▷ p₂
      = (f₁ ◁ d ≫ x ▷ p₂) ≫ v₂ ▷ p₂ := by rw [e1]
    _ = f₁ ◁ d ≫ (x ▷ p₂ ≫ v₂ ▷ p₂) := by rw [Category.assoc]
    _ = f₁ ◁ d ≫ ((x ≫ v₂) ▷ p₂) := by rw [← Bicategory.comp_whiskerRight]
    _ = f₁ ◁ d ≫ ((v₁ ≫ x') ▷ p₂) := by rw [h]
    _ = f₁ ◁ d ≫ (v₁ ▷ p₂ ≫ x' ▷ p₂) := by rw [Bicategory.comp_whiskerRight]
    _ = (f₁ ◁ d ≫ v₁ ▷ p₂) ≫ x' ▷ p₂ := by rw [← Category.assoc]
    _ = (v₁ ▷ p₁ ≫ g₁ ◁ d) ≫ x' ▷ p₂ := by rw [Bicategory.whisker_exchange]
    _ = v₁ ▷ p₁ ≫ (g₁ ◁ d ≫ x' ▷ p₂) := by rw [Category.assoc]
    _ = v₁ ▷ p₁ ≫ (x' ▷ p₁ ≫ g₂ ◁ d) := by rw [← e2]

/-- Dressed interchanger naturality on the left: `interchanger_nat_left`
transported under passive `Δ` (right-whiskered by `pfWhiskerLeft F'' θᵢ`).
Instantiation of `whiskerRight_square_dressed` with
`x := pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F'' θ`,
`vᵢ := (interchanger ηᵢ θ).hom`,
`x' := pfWhiskerLeft F' θ ◁ pfWhiskerRightMod G' Γ`,
`d := pfWhiskerLeftMod F'' Δ`, `pᵢ := pfWhiskerLeft F'' θᵢ`. -/
private theorem interchanger_nat_left_dressed {F' F'' : Hom A B}
    {G G' G'' : Hom B C} (θ : G ⟶ G')
    {η₁ η₂ : F' ⟶ F''} {θ₁ θ₂ : G' ⟶ G''}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) :
    (((pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F'' θ) ▷ pfWhiskerLeft F'' θ₁ ≫
      (pfWhiskerRight η₂ G ≫ pfWhiskerLeft F'' θ) ◁ pfWhiskerLeftMod F'' Δ) ≫
      (interchanger η₂ θ).hom ▷ pfWhiskerLeft F'' θ₂) =
    ((interchanger η₁ θ).hom ▷ pfWhiskerLeft F'' θ₁ ≫
      ((pfWhiskerLeft F' θ ◁ pfWhiskerRightMod G' Γ) ▷ pfWhiskerLeft F'' θ₁ ≫
        (pfWhiskerLeft F' θ ≫ pfWhiskerRight η₂ G') ◁
          pfWhiskerLeftMod F'' Δ)) := by
  exact whiskerRight_square_dressed (interchanger_nat_left Γ θ)

/-- Structural core of `compMapComp`, as explicit `Step1 ≪≫ Rest` pasting.
Unfolds to the verbatim seven-factor composite, so the public
`compMapComp`/component `rfl` projections are unchanged. -/
private def compMapCompCore {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G') (η' : F' ⟶ F'') (θ' : G' ⟶ G'') :
    compMap A B C (η ≫ η') (θ ≫ θ') ≅
      compMap A B C η θ ≫ compMap A B C η' θ' :=
  compMapCompStep1 A B C η θ η' θ' ≪≫
    compMapCompRest A B C η θ η' θ'

set_option backward.isDefEq.respectTransparency false in
/-- Modification-level naturality of the compositor on the left, via the
dressed Step1 helper, structural associator coherence, and the dressed
interchanger use (`Δ` passive, moved by whisker exchange). Explicit
`calc`/named-step pasting over the factored `Step1 ≪≫ Rest` word. -/
private theorem compMapComp_nat_left {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G')
    {η₁ η₂ : F' ⟶ F''} {θ₁ θ₂ : G' ⟶ G''}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) :
    hcompMod (η ◁ Γ) (θ ◁ Δ) ≫ (compMapComp A B C η θ η₂ θ₂).hom =
      (compMapComp A B C η θ η₁ θ₁).hom ≫ hcomp η θ ◁ hcompMod Γ Δ := by
  have e1 : compMapComp A B C η θ η₁ θ₁ =
      compMapCompCore A B C η θ η₁ θ₁ := rfl
  have e2 : compMapComp A B C η θ η₂ θ₂ =
      compMapCompCore A B C η θ η₂ θ₂ := rfl
  have hStep1 := compMapCompStep1_nat_dressed A B C η θ Γ Δ
  have hDressed := interchanger_nat_left_dressed A B C θ Γ Δ
  have hOuter := congrArg (fun m => pfWhiskerRight η G ◁ m) hDressed
  have hCore1 : (compMapCompCore A B C η θ η₁ θ₁).hom =
      (compMapCompStep1 A B C η θ η₁ θ₁).hom ≫
        (compMapCompRest A B C η θ η₁ θ₁).hom := by
    simp only [compMapCompCore, compMapCompStep1, compMapCompRest,
      Iso.trans_hom]
  have hCore2 : (compMapCompCore A B C η θ η₂ θ₂).hom =
      (compMapCompStep1 A B C η θ η₂ θ₂).hom ≫
        (compMapCompRest A B C η θ η₂ θ₂).hom := by
    simp only [compMapCompCore, compMapCompStep1, compMapCompRest,
      Iso.trans_hom]
  have hHcomp : hcompMod (η ◁ Γ) (θ ◁ Δ) =
      (pfWhiskerRightMod G (η ◁ Γ) ▷ pfWhiskerLeft F'' (θ ≫ θ₁)) ≫
        (pfWhiskerRight (η ≫ η₂) G ◁ pfWhiskerLeftMod F'' (θ ◁ Δ)) := rfl
  have hStep1Iso : (compMapCompStep1 A B C η θ η₂ θ₂).hom =
      ((pfWhiskerRightVcomp (η := η) (η' := η₂) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ ≫ θ₂)) := by
    simp only [compMapCompStep1, whiskerRightIso_hom]
  have hStep1Iso1 : (compMapCompStep1 A B C η θ η₁ θ₁).hom =
      ((pfWhiskerRightVcomp (η := η) (η' := η₁) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ ≫ θ₁)) := by
    simp only [compMapCompStep1, whiskerRightIso_hom]
  rw [e1, e2, hCore1, hCore2, hHcomp, hStep1Iso, hStep1Iso1]
  have hStep1Tail := congrArg
    (fun m => m ≫ (compMapCompRest A B C η θ η₂ θ₂).hom) hStep1
  calc ((pfWhiskerRightMod G (η ◁ Γ) ▷ pfWhiskerLeft F'' (θ ≫ θ₁)) ≫
            (pfWhiskerRight (η ≫ η₂) G ◁ pfWhiskerLeftMod F'' (θ ◁ Δ))) ≫
          (((pfWhiskerRightVcomp (η := η) (η' := η₂) (H := G)).hom ▷
              pfWhiskerLeft F'' (θ ≫ θ₂)) ≫
            (compMapCompRest A B C η θ η₂ θ₂).hom)
        = ((((pfWhiskerRightVcomp (η := η) (η' := η₁) (H := G)).hom ▷
              pfWhiskerLeft F'' (θ ≫ θ₁)) ≫
            ((pfWhiskerRight η G ≫ pfWhiskerRight η₁ G) ◁
              pfWhiskerLeftMod F'' (θ ◁ Δ)) ≫
            ((pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ) ▷
              pfWhiskerLeft F'' (θ ≫ θ₂))) ≫
          (compMapCompRest A B C η θ η₂ θ₂).hom) := by
        simpa only [Category.assoc] using hStep1Tail
      _ = (((pfWhiskerRightVcomp (η := η) (η' := η₁) (H := G)).hom ▷
              pfWhiskerLeft F'' (θ ≫ θ₁)) ≫
            (compMapCompRest A B C η θ η₁ θ₁).hom) ≫
              hcomp η θ ◁ hcompMod Γ Δ := by
        have hRestCoherence :
            (((pfWhiskerRight η G ≫ pfWhiskerRight η₁ G) ◁
              pfWhiskerLeftMod F'' (θ ◁ Δ)) ≫
              ((pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ) ▷
                pfWhiskerLeft F'' (θ ≫ θ₂))) ≫
              (compMapCompRest A B C η θ η₂ θ₂).hom =
            (compMapCompRest A B C η θ η₁ θ₁).hom ≫
              hcomp η θ ◁ hcompMod Γ Δ := by
          have hDconv : pfWhiskerLeftMod F'' (θ ◁ Δ) =
              pfWhiskerLeft F'' θ ◁ pfWhiskerLeftMod F'' Δ :=
            pfWhiskerLeftMod_whiskerLeft A B C F'' θ Δ
          have hExPassive :
              (((pfWhiskerRight η G ≫ pfWhiskerRight η₁ G) ◁
                (pfWhiskerLeft F'' θ ◁ pfWhiskerLeftMod F'' Δ)) ≫
                ((pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ) ▷
                  (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₂))) =
              (((pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ) ▷
                (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)) ≫
                ((pfWhiskerRight η G ≫ pfWhiskerRight η₂ G) ◁
                  (pfWhiskerLeft F'' θ ◁ pfWhiskerLeftMod F'' Δ))) :=
            Bicategory.whisker_exchange _ _
          unfold compMapCompRest hcompMod hcomp
          simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
            Iso.symm_hom, Category.assoc, pfWhiskerLeft_vcomp]
          rw [hDconv]
          rw [← Category.assoc, hExPassive, Category.assoc]
          have hConvL :
              ((((pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ) ▷
                    (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)) ≫
                  ((pfWhiskerRight η G ≫ pfWhiskerRight η₂ G) ◁
                    (pfWhiskerLeft F'' θ ◁ pfWhiskerLeftMod F'' Δ))) ≫
                (α_ (pfWhiskerRight η G) (pfWhiskerRight η₂ G)
                  (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₂)).hom ≫
                pfWhiskerRight η G ◁
                  (α_ (pfWhiskerRight η₂ G) (pfWhiskerLeft F'' θ)
                    (pfWhiskerLeft F'' θ₂)).inv) =
              ((α_ (pfWhiskerRight η G ≫ pfWhiskerRight η₁ G)
                    (pfWhiskerLeft F'' θ)
                    (pfWhiskerLeft F'' θ₁)).inv ≫
                ((((α_ (pfWhiskerRight η G) (pfWhiskerRight η₁ G)
                    (pfWhiskerLeft F'' θ)).hom ▷
                  pfWhiskerLeft F'' θ₁) ≫
                  ((α_ (pfWhiskerRight η G)
                      (pfWhiskerRight η₁ G ≫ pfWhiskerLeft F'' θ)
                      (pfWhiskerLeft F'' θ₁)).hom ≫
                    (pfWhiskerRight η G ◁
                      ((((pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F'' θ) ▷
                            pfWhiskerLeft F'' θ₁) ≫
                        ((pfWhiskerRight η₂ G ≫ pfWhiskerLeft F'' θ) ◁
                          pfWhiskerLeftMod F'' Δ)))))))) := by
            have hGammaMid :
                ((pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ) ▷
                    (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁) ≫
                  (α_ (pfWhiskerRight η G) (pfWhiskerRight η₂ G)
                    (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)).hom) =
                ((α_ (pfWhiskerRight η G) (pfWhiskerRight η₁ G)
                    (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)).hom ≫
                  pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ ▷
                    (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)) :=
              Bicategory.associator_naturality_middle _ _ _
            have hDeltaRight :
                ((pfWhiskerRight η G ≫ pfWhiskerRight η₂ G) ◁
                    (pfWhiskerLeft F'' θ ◁ pfWhiskerLeftMod F'' Δ) ≫
                  (α_ (pfWhiskerRight η G) (pfWhiskerRight η₂ G)
                    (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₂)).hom) =
                ((α_ (pfWhiskerRight η G) (pfWhiskerRight η₂ G)
                    (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)).hom ≫
                  pfWhiskerRight η G ◁ pfWhiskerRight η₂ G ◁
                    (pfWhiskerLeft F'' θ ◁ pfWhiskerLeftMod F'' Δ)) :=
              Bicategory.associator_naturality_right _ _ _
            have hWRC :
                (pfWhiskerRightMod G Γ ▷
                  (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)) =
                ((α_ (pfWhiskerRight η₁ G) (pfWhiskerLeft F'' θ)
                    (pfWhiskerLeft F'' θ₁)).inv ≫
                  ((pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F'' θ) ▷
                    pfWhiskerLeft F'' θ₁) ≫
                  (α_ (pfWhiskerRight η₂ G) (pfWhiskerLeft F'' θ)
                    (pfWhiskerLeft F'' θ₁)).hom) :=
              Bicategory.whiskerRight_comp _ _ _
            have hCWL :
                ((pfWhiskerRight η₂ G ≫ pfWhiskerLeft F'' θ) ◁
                  pfWhiskerLeftMod F'' Δ) =
                ((α_ (pfWhiskerRight η₂ G) (pfWhiskerLeft F'' θ)
                    (pfWhiskerLeft F'' θ₁)).hom ≫
                  (pfWhiskerRight η₂ G ◁
                    (pfWhiskerLeft F'' θ ◁ pfWhiskerLeftMod F'' Δ)) ≫
                  (α_ (pfWhiskerRight η₂ G) (pfWhiskerLeft F'' θ)
                    (pfWhiskerLeft F'' θ₂)).inv) :=
              Bicategory.comp_whiskerLeft _ _ _
            have hPentInv :
                ((((α_ (pfWhiskerRight η G ≫ pfWhiskerRight η₁ G)
                    (pfWhiskerLeft F'' θ)
                    (pfWhiskerLeft F'' θ₁)).inv ≫
                  (α_ (pfWhiskerRight η G) (pfWhiskerRight η₁ G)
                    (pfWhiskerLeft F'' θ)).hom ▷
                    pfWhiskerLeft F'' θ₁) ≫
                  (α_ (pfWhiskerRight η G)
                    (pfWhiskerRight η₁ G ≫ pfWhiskerLeft F'' θ)
                    (pfWhiskerLeft F'' θ₁)).hom)) =
                ((α_ (pfWhiskerRight η G) (pfWhiskerRight η₁ G)
                    (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)).hom ≫
                  pfWhiskerRight η G ◁
                    (α_ (pfWhiskerRight η₁ G) (pfWhiskerLeft F'' θ)
                      (pfWhiskerLeft F'' θ₁)).inv) := by
              rw [Category.assoc]
              exact Bicategory.pentagon_inv_hom_hom_hom_inv _ _ _ _
            simp only [Category.assoc, Bicategory.whiskerLeft_comp,
              Bicategory.associator_naturality_middle_assoc,
              Bicategory.associator_naturality_right_assoc]
            rw [hWRC, hCWL]
            simp only [Bicategory.whiskerLeft_comp, Category.assoc]
            simp only [← Category.assoc]
            rw [hPentInv]
          rw [← Category.assoc
              (((pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ) ▷
                (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁))) _ _,
            ← Category.assoc
              ((α_ (pfWhiskerRight η G) (pfWhiskerRight η₂ G)
                (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₂)).hom) _ _,
            ← Category.assoc
              ((((pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ) ▷
                (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁))) ≫
                (((pfWhiskerRight η G ≫ pfWhiskerRight η₂ G) ◁
                  (pfWhiskerLeft F'' θ ◁ pfWhiskerLeftMod F'' Δ)))) _ _,
            hConvL, Category.assoc]
          rw [Category.assoc
              (((α_ (pfWhiskerRight η G) (pfWhiskerRight η₁ G)
                (pfWhiskerLeft F'' θ)).hom ▷
                pfWhiskerLeft F'' θ₁))
              (((α_ (pfWhiskerRight η G)
                (pfWhiskerRight η₁ G ≫ pfWhiskerLeft F'' θ)
                (pfWhiskerLeft F'' θ₁)).hom ≫
                (pfWhiskerRight η G ◁
                  ((((pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F'' θ) ▷
                        pfWhiskerLeft F'' θ₁) ≫
                    ((pfWhiskerRight η₂ G ≫ pfWhiskerLeft F'' θ) ◁
                      pfWhiskerLeftMod F'' Δ)))))) _,
            Category.assoc
              ((α_ (pfWhiskerRight η G)
                (pfWhiskerRight η₁ G ≫ pfWhiskerLeft F'' θ)
                (pfWhiskerLeft F'' θ₁)).hom)
              (pfWhiskerRight η G ◁
                ((((pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F'' θ) ▷
                      pfWhiskerLeft F'' θ₁) ≫
                  ((pfWhiskerRight η₂ G ≫ pfWhiskerLeft F'' θ) ◁
                    pfWhiskerLeftMod F'' Δ)))) _,
            ← Category.assoc
              (pfWhiskerRight η G ◁ ((((pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F'' θ) ▷
                pfWhiskerLeft F'' θ₁) ≫ ((pfWhiskerRight η₂ G ≫ pfWhiskerLeft F'' θ) ◁
                pfWhiskerLeftMod F'' Δ))))
              (pfWhiskerRight η G ◁ ((interchanger η₂ θ).hom ▷ pfWhiskerLeft F'' θ₂)) _,
            ← Bicategory.whiskerLeft_comp (pfWhiskerRight η G)
              ((((pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F'' θ) ▷ pfWhiskerLeft F'' θ₁) ≫
                ((pfWhiskerRight η₂ G ≫ pfWhiskerLeft F'' θ) ◁ pfWhiskerLeftMod F'' Δ)))
              (((interchanger η₂ θ).hom ▷ pfWhiskerLeft F'' θ₂)),
            hOuter,
            Bicategory.whiskerLeft_comp (pfWhiskerRight η G)
              (((interchanger η₁ θ).hom ▷ pfWhiskerLeft F'' θ₁))
              ((((pfWhiskerLeft F' θ ◁ pfWhiskerRightMod G' Γ) ▷ pfWhiskerLeft F'' θ₁) ≫
                ((pfWhiskerLeft F' θ ≫ pfWhiskerRight η₂ G') ◁ pfWhiskerLeftMod F'' Δ))),
            Category.assoc
              (pfWhiskerRight η G ◁ ((interchanger η₁ θ).hom ▷ pfWhiskerLeft F'' θ₁))
              (pfWhiskerRight η G ◁ ((((pfWhiskerLeft F' θ ◁ pfWhiskerRightMod G' Γ) ▷
                pfWhiskerLeft F'' θ₁) ≫ ((pfWhiskerLeft F' θ ≫ pfWhiskerRight η₂ G') ◁
                pfWhiskerLeftMod F'' Δ)))) _]
          simp only [Category.assoc, Bicategory.whiskerLeft_comp,
            Bicategory.associator_inv_naturality_middle_assoc,
            Bicategory.associator_inv_naturality_right_assoc]
          unfold hcomp
          have hPent : (α_ (pfWhiskerRight η G ≫ pfWhiskerRight η₁ G)
              (pfWhiskerLeft F'' θ) (pfWhiskerLeft F'' θ₁)).inv ≫
              (α_ (pfWhiskerRight η G) (pfWhiskerRight η₁ G)
                (pfWhiskerLeft F'' θ)).hom ▷ pfWhiskerLeft F'' θ₁ ≫
              (α_ (pfWhiskerRight η G)
                (pfWhiskerRight η₁ G ≫ pfWhiskerLeft F'' θ)
                (pfWhiskerLeft F'' θ₁)).hom =
            (α_ (pfWhiskerRight η G) (pfWhiskerRight η₁ G)
              (pfWhiskerLeft F'' θ ≫ pfWhiskerLeft F'' θ₁)).hom ≫
              pfWhiskerRight η G ◁
                (α_ (pfWhiskerRight η₁ G) (pfWhiskerLeft F'' θ)
                  (pfWhiskerLeft F'' θ₁)).inv :=
            Bicategory.pentagon_inv_hom_hom_hom_inv _ _ _ _
          bicat_rewrite using hPent
          nth_rewrite 1 [compMapCompRestNatPrefix_fold_tail A B C η η₁ θ θ₁ _]
          nth_rewrite 1 [compMapCompRestNatPrefix_fold_tail_right A B C η η₁ θ θ₁ _]
          have hSufMid :
              ((((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                    pfWhiskerRightMod G' Γ) ▷ pfWhiskerLeft F'' θ₁) ≫
                (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                  (pfWhiskerRight η₂ G') (pfWhiskerLeft F'' θ₁)).hom) =
              ((α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                  (pfWhiskerRight η₁ G') (pfWhiskerLeft F'' θ₁)).hom ≫
                (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                  pfWhiskerRightMod G' Γ ▷ pfWhiskerLeft F'' θ₁) :=
            Bicategory.associator_naturality_middle _ _ _
          simp only [Bicategory.whiskerRightIso_inv]
          have hSufRight :
              ((((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ≫
                    pfWhiskerRight η₂ G') ◁ pfWhiskerLeftMod F'' Δ) ≫
                (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                  (pfWhiskerRight η₂ G') (pfWhiskerLeft F'' θ₂)).hom) =
              ((α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                  (pfWhiskerRight η₂ G') (pfWhiskerLeft F'' θ₁)).hom ≫
                (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                  pfWhiskerRight η₂ G' ◁ pfWhiskerLeftMod F'' Δ) :=
            Bicategory.associator_naturality_right _ _ _
          have hGammaRight :
              (((pfWhiskerRight η G ◁ pfWhiskerLeft F' θ ◁
                    pfWhiskerRightMod G' Γ) ▷ pfWhiskerLeft F'' θ₁) ≫
                ((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                    (pfWhiskerRight η₂ G')).inv ▷ pfWhiskerLeft F'' θ₁)) =
              (((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                    (pfWhiskerRight η₁ G')).inv ▷ pfWhiskerLeft F'' θ₁) ≫
                (((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                    pfWhiskerRightMod G' Γ) ▷ pfWhiskerLeft F'' θ₁)) := by
            have hInner :
                (pfWhiskerRight η G ◁ pfWhiskerLeft F' θ ◁
                    pfWhiskerRightMod G' Γ) ≫
                  (α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                    (pfWhiskerRight η₂ G')).inv =
                (α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                  (pfWhiskerRight η₁ G')).inv ≫
                  (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                    pfWhiskerRightMod G' Γ :=
              Bicategory.associator_inv_naturality_right _ _ _
            calc (((pfWhiskerRight η G ◁ pfWhiskerLeft F' θ ◁
                        pfWhiskerRightMod G' Γ) ▷ pfWhiskerLeft F'' θ₁) ≫
                      ((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                        (pfWhiskerRight η₂ G')).inv ▷ pfWhiskerLeft F'' θ₁))
                  = (((pfWhiskerRight η G ◁ pfWhiskerLeft F' θ ◁
                          pfWhiskerRightMod G' Γ) ≫
                        (α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                          (pfWhiskerRight η₂ G')).inv) ▷
                        pfWhiskerLeft F'' θ₁) := by
                    rw [← Bicategory.comp_whiskerRight]
                _ = (((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                          (pfWhiskerRight η₁ G')).inv ≫
                        (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                          pfWhiskerRightMod G' Γ) ▷
                        pfWhiskerLeft F'' θ₁) := by
                    rw [hInner]
                _ = (((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                          (pfWhiskerRight η₁ G')).inv ▷
                        pfWhiskerLeft F'' θ₁) ≫
                      (((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                          pfWhiskerRightMod G' Γ) ▷
                        pfWhiskerLeft F'' θ₁)) := by
                    rw [Bicategory.comp_whiskerRight]
          have hHcompModFold :
              (((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                  (pfWhiskerRightMod G' Γ ▷ pfWhiskerLeft F'' θ₁)) ≫
                (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                  (pfWhiskerRight η₂ G' ◁ pfWhiskerLeftMod F'' Δ)) =
              hcomp η θ ◁ hcompMod Γ Δ := by
            rw [← Bicategory.whiskerLeft_comp]
            rfl
          have hLeftFold :
              ((pfWhiskerRight η G ◁ pfWhiskerLeft F' θ ◁
                    pfWhiskerRightMod G' Γ) ▷ pfWhiskerLeft F'' θ₁) ≫
                ((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ ≫
                    pfWhiskerRight η₂ G') ◁ pfWhiskerLeftMod F'' Δ) ≫
                ((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                    (pfWhiskerRight η₂ G')).inv ▷
                  pfWhiskerLeft F'' θ₂) ≫
                (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                  (pfWhiskerRight η₂ G') (pfWhiskerLeft F'' θ₂)).hom =
              ((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                    (pfWhiskerRight η₁ G')).inv ▷
                  pfWhiskerLeft F'' θ₁) ≫
                (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                  (pfWhiskerRight η₁ G') (pfWhiskerLeft F'' θ₁)).hom ≫
                hcomp η θ ◁ hcompMod Γ Δ := by
            have hAssocBridge :
                (((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ ≫
                      pfWhiskerRight η₂ G') ◁ pfWhiskerLeftMod F'' Δ) ≫
                  ((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                      (pfWhiskerRight η₂ G')).inv ▷
                    pfWhiskerLeft F'' θ₂)) =
                (((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                      (pfWhiskerRight η₂ G')).inv ▷
                    pfWhiskerLeft F'' θ₁) ≫
                  (((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ≫
                      pfWhiskerRight η₂ G') ◁
                    pfWhiskerLeftMod F'' Δ)) :=
              Bicategory.whisker_exchange _ _
            calc ((pfWhiskerRight η G ◁ pfWhiskerLeft F' θ ◁
                        pfWhiskerRightMod G' Γ) ▷ pfWhiskerLeft F'' θ₁) ≫
                    ((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ ≫
                        pfWhiskerRight η₂ G') ◁ pfWhiskerLeftMod F'' Δ) ≫
                    ((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                        (pfWhiskerRight η₂ G')).inv ▷
                      pfWhiskerLeft F'' θ₂) ≫
                    (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                      (pfWhiskerRight η₂ G') (pfWhiskerLeft F'' θ₂)).hom
                = ((pfWhiskerRight η G ◁ pfWhiskerLeft F' θ ◁
                        pfWhiskerRightMod G' Γ) ▷ pfWhiskerLeft F'' θ₁) ≫
                    ((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                        (pfWhiskerRight η₂ G')).inv ▷
                      pfWhiskerLeft F'' θ₁) ≫
                    (((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ≫
                        pfWhiskerRight η₂ G') ◁ pfWhiskerLeftMod F'' Δ) ≫
                    (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                      (pfWhiskerRight η₂ G') (pfWhiskerLeft F'' θ₂)).hom := by
                  rw [← Category.assoc
                    ((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ ≫
                        pfWhiskerRight η₂ G') ◁ pfWhiskerLeftMod F'' Δ)
                    (((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                        (pfWhiskerRight η₂ G')).inv ▷
                      pfWhiskerLeft F'' θ₂))
                    (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                      (pfWhiskerRight η₂ G') (pfWhiskerLeft F'' θ₂)).hom,
                    hAssocBridge,
                    Category.assoc
                    (((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                        (pfWhiskerRight η₂ G')).inv ▷
                      pfWhiskerLeft F'' θ₁))
                    (((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ≫
                        pfWhiskerRight η₂ G') ◁ pfWhiskerLeftMod F'' Δ)
                    (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                      (pfWhiskerRight η₂ G') (pfWhiskerLeft F'' θ₂)).hom]
              _ = ((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                        (pfWhiskerRight η₁ G')).inv ▷
                      pfWhiskerLeft F'' θ₁) ≫
                    (((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                        pfWhiskerRightMod G' Γ) ▷
                      pfWhiskerLeft F'' θ₁) ≫
                    (((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ≫
                        pfWhiskerRight η₂ G') ◁ pfWhiskerLeftMod F'' Δ) ≫
                    (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                      (pfWhiskerRight η₂ G') (pfWhiskerLeft F'' θ₂)).hom := by
                  rw [← Category.assoc
                    ((pfWhiskerRight η G ◁ pfWhiskerLeft F' θ ◁
                        pfWhiskerRightMod G' Γ) ▷ pfWhiskerLeft F'' θ₁)
                    (((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                        (pfWhiskerRight η₂ G')).inv ▷
                      pfWhiskerLeft F'' θ₁))
                    ((((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ≫
                        pfWhiskerRight η₂ G') ◁ pfWhiskerLeftMod F'' Δ) ≫
                      (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                        (pfWhiskerRight η₂ G') (pfWhiskerLeft F'' θ₂)).hom),
                    hGammaRight,
                    Category.assoc
                    (((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                        (pfWhiskerRight η₁ G')).inv ▷
                      pfWhiskerLeft F'' θ₁))
                    (((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                        pfWhiskerRightMod G' Γ) ▷
                      pfWhiskerLeft F'' θ₁)
                    ((((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ≫
                        pfWhiskerRight η₂ G') ◁ pfWhiskerLeftMod F'' Δ) ≫
                      (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                        (pfWhiskerRight η₂ G') (pfWhiskerLeft F'' θ₂)).hom)]
              _ = ((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                        (pfWhiskerRight η₁ G')).inv ▷
                      pfWhiskerLeft F'' θ₁) ≫
                    (((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                        pfWhiskerRightMod G' Γ) ▷
                      pfWhiskerLeft F'' θ₁) ≫
                    (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                      (pfWhiskerRight η₂ G') (pfWhiskerLeft F'' θ₁)).hom ≫
                    ((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                      pfWhiskerRight η₂ G' ◁ pfWhiskerLeftMod F'' Δ) := by
                  rw [hSufRight]
              _ = ((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                        (pfWhiskerRight η₁ G')).inv ▷
                      pfWhiskerLeft F'' θ₁) ≫
                    (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                      (pfWhiskerRight η₁ G') (pfWhiskerLeft F'' θ₁)).hom ≫
                    (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                      pfWhiskerRightMod G' Γ ▷ pfWhiskerLeft F'' θ₁ ≫
                    ((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                      pfWhiskerRight η₂ G' ◁ pfWhiskerLeftMod F'' Δ) := by
                  rw [← Category.assoc
                    (((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                        pfWhiskerRightMod G' Γ) ▷
                      pfWhiskerLeft F'' θ₁)
                    (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                      (pfWhiskerRight η₂ G') (pfWhiskerLeft F'' θ₁)).hom
                    ((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                      pfWhiskerRight η₂ G' ◁ pfWhiskerLeftMod F'' Δ),
                    hSufMid,
                    Category.assoc
                    (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                      (pfWhiskerRight η₁ G') (pfWhiskerLeft F'' θ₁)).hom
                    ((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                      pfWhiskerRightMod G' Γ ▷ pfWhiskerLeft F'' θ₁)
                    ((pfWhiskerRight η G ≫ pfWhiskerLeft F' θ) ◁
                      pfWhiskerRight η₂ G' ◁ pfWhiskerLeftMod F'' Δ)]
              _ = ((α_ (pfWhiskerRight η G) (pfWhiskerLeft F' θ)
                        (pfWhiskerRight η₁ G')).inv ▷
                      pfWhiskerLeft F'' θ₁) ≫
                    (α_ (pfWhiskerRight η G ≫ pfWhiskerLeft F' θ)
                      (pfWhiskerRight η₁ G') (pfWhiskerLeft F'' θ₁)).hom ≫
                    hcomp η θ ◁ hcompMod Γ Δ := by
                  rw [hHcompModFold]
          have hTail := hLeftFold
          have hLifted :=
            precompose_eq (compMapCompRestNatPrefix A B C η η₁ θ θ₁) hTail
          simpa only [Category.assoc, Bicategory.whiskerLeft_comp, hcompMod] using hLifted
        rw [Category.assoc ((pfWhiskerRightVcomp (η := η) (η' := η₁) (H := G)).hom ▷
              pfWhiskerLeft F'' (θ ≫ θ₁)) (((pfWhiskerRight η G ≫
              pfWhiskerRight η₁ G) ◁ pfWhiskerLeftMod F'' (θ ◁ Δ)) ≫
            ((pfWhiskerRight η G ◁ pfWhiskerRightMod G Γ) ▷
              pfWhiskerLeft F'' (θ ≫ θ₂))) (compMapCompRest A B C η θ η₂ θ₂).hom,
          hRestCoherence, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Composition preserves left whiskering, via cancellation of the terminal
compositor. -/
private theorem compMap₂WhiskerLeftLaw {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G')
    {η₁ η₂ : F' ⟶ F''} {θ₁ θ₂ : G' ⟶ G''}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) :
    compMap₂ A B C (η ◁ Γ) (θ ◁ Δ) =
      (compMapComp A B C η θ η₁ θ₁).hom ≫
        compMap A B C η θ ◁ compMap₂ A B C Γ Δ ≫
        (compMapComp A B C η θ η₂ θ₂).inv := by
  rw [← cancel_mono (compMapComp A B C η θ η₂ θ₂).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact compMapComp_nat_left A B C η θ Γ Δ

/-- Right-variance component identity: component splitting of the
right-whiskered modification `(Γ ▷ φ)` under `pfWhiskerRightMod G`.

`pfWhiskerRightMod G` acts via `G.map₂`, which preserves right whiskering
only up to the `mapComp` conjugacy sandwich; this pins that sandwich with
explicit endpoints for `compMapComp_nat_right`. Compositor factors stay opaque: only
`pfWhiskerRightMod_app`, `whiskerRight_as_app`, and `map₂_whisker_right`
rewrite here. -/
private theorem pfWhiskerRightMod_whiskerRight_app {F F' F'' : Hom A B}
    {η₁ η₂ : F ⟶ F'} (Γ : η₁ ⟶ η₂) (φ : F' ⟶ F'')
    (G : Hom B C) (a : A) :
    (pfWhiskerRightMod G (Γ ▷ φ)).as.app a =
      (G.mapComp (η₁.app a) (φ.app a)).hom ≫
        (pfWhiskerRightMod G Γ).as.app a ▷ G.map (φ.app a) ≫
        (G.mapComp (η₂.app a) (φ.app a)).inv := by
  simp only [pfWhiskerRightMod_app, StrongTrans.whiskerRight_as_app]
  exact G.map₂_whisker_right (Γ.as.app a) (φ.app a)

/-- Dressed interchanger naturality on the right, at components: the
both-varying component identity for `compMapComp_nat_right`.

Component-level mirror of `interchanger_nat_left_dressed`: the fixed-`φ` /
`Δ`-varying interchanger step (cf. `interchanger_nat_right φ Δ`) with the
passive `Γ`-piece moved by whisker exchange. The `Δ`-block carries the
`ψ`-shell and the token `(θ₂.naturality (φ.app a)).hom`, with all
`Γ`/`Δ`/`φ`/`ψ` endpoints explicit; both indices vary across the square
(the `Γ`-piece and the `Δ`-block are re-whiskered from one side to the
other). Closed by a single `Bicategory.whisker_exchange` instance.

The `G.mapComp` shells live one level up: the assembly enters through the
compositor sandwich
`(G.mapComp (η₁.app a) (φ.app a)).hom ≫
(pfWhiskerRightMod G Γ).as.app a ▷ G.map (φ.app a) ≫
(G.mapComp (η₂.app a) (φ.app a)).inv`
(`pfWhiskerRightMod_whiskerRight_app`), distributes the `▷`-shells, and
descends to this split spine — exactly as `compMapComp_nat_left` lifts
`interchanger_nat_left_dressed` by `congrArg`. Compositor factors stay
opaque. -/
private theorem interchanger_nat_right_dressed_app {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {η₁ η₂ : F ⟶ F'} {θ₁ θ₂ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'')
    (a : A) :
    ((G.map₂ (Γ.as.app a) ▷
        (G.map (φ.app a) ≫ (θ₁.app ((F'' : A ⥤ᵖ B).obj a) ≫
          ψ.app ((F'' : A ⥤ᵖ B).obj a)))) ≫
      (G.map (η₂.app a) ◁
        ((G.map (φ.app a) ◁
            (Δ.as.app ((F'' : A ⥤ᵖ B).obj a) ▷
              ψ.app ((F'' : A ⥤ᵖ B).obj a))) ≫
          (α_ (G.map (φ.app a)) (θ₂.app ((F'' : A ⥤ᵖ B).obj a))
            (ψ.app ((F'' : A ⥤ᵖ B).obj a))).inv ≫
          ((θ₂.naturality (φ.app a)).hom ▷
            ψ.app ((F'' : A ⥤ᵖ B).obj a))))) =
      ((G.map (η₁.app a) ◁
        ((G.map (φ.app a) ◁
            (Δ.as.app ((F'' : A ⥤ᵖ B).obj a) ▷
              ψ.app ((F'' : A ⥤ᵖ B).obj a))) ≫
          (α_ (G.map (φ.app a)) (θ₂.app ((F'' : A ⥤ᵖ B).obj a))
            (ψ.app ((F'' : A ⥤ᵖ B).obj a))).inv ≫
          ((θ₂.naturality (φ.app a)).hom ▷
            ψ.app ((F'' : A ⥤ᵖ B).obj a)))) ≫
        (G.map₂ (Γ.as.app a) ▷
          ((θ₂.app ((F' : A ⥤ᵖ B).obj a) ≫ G'.map (φ.app a)) ≫
            ψ.app ((F'' : A ⥤ᵖ B).obj a)))) := by
  exact (Bicategory.whisker_exchange _ _).symm

/-- Modification naturality follow-up for the right-variance `Δ`-block, at
components: the `α`-normalized `ψ`-shelled form of
`Δ.as.naturality (φ.app a)`.

The LHS is the exact inner occurrence from `interchanger_nat_right_dressed_app`
(`G.map f ◁ (d₂ ▷ P) ≫ α₂.inv ≫ N₂ ▷ P`, without the outer `M ◁ ·` spine so it
reuses for both `η₁`/`η₂` outers via a later `congrArg (M ◁ ·)` lift); the RHS is
the distributed shelled form (`α₁.inv ≫ N₁ ▷ P ≫ (d₁ ▷ G'f) ▷ P`) with every
`Γ`/`Δ`/`φ`/`ψ` endpoint explicit. Closed by single-fire `congrArg (· ▷ P)` +
`comp_whiskerRight` distribution plus one `associator_inv_naturality_middle`
move, with explicit `Category.assoc` reassociations only. Compositor factors
stay opaque. -/
private theorem delta_pshell_naturality_middle_app {F' F'' : Hom A B}
    {G G' G'' : Hom B C} {θ₁ θ₂ : G ⟶ G'}
    (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'')
    (a : A) :
    (G.map (φ.app a) ◁
        (Δ.as.app ((F'' : A ⥤ᵖ B).obj a) ▷
          ψ.app ((F'' : A ⥤ᵖ B).obj a)) ≫
      (α_ (G.map (φ.app a)) (θ₂.app ((F'' : A ⥤ᵖ B).obj a))
        (ψ.app ((F'' : A ⥤ᵖ B).obj a))).inv ≫
      ((θ₂.naturality (φ.app a)).hom ▷
        ψ.app ((F'' : A ⥤ᵖ B).obj a))) =
    ((α_ (G.map (φ.app a)) (θ₁.app ((F'' : A ⥤ᵖ B).obj a))
        (ψ.app ((F'' : A ⥤ᵖ B).obj a))).inv ≫
      (((θ₁.naturality (φ.app a)).hom ▷
          ψ.app ((F'' : A ⥤ᵖ B).obj a)) ≫
        (((Δ.as.app ((F' : A ⥤ᵖ B).obj a) ▷ G'.map (φ.app a)) ▷
          ψ.app ((F'' : A ⥤ᵖ B).obj a))))) := by
  have hMod := Δ.as.naturality (φ.app a)
  have hShell := congrArg
    (fun m => m ▷ ψ.app ((F'' : A ⥤ᵖ B).obj a)) hMod
  have hDist : (((G.map (φ.app a) ◁
        Δ.as.app ((F'' : A ⥤ᵖ B).obj a)) ▷
        ψ.app ((F'' : A ⥤ᵖ B).obj a)) ≫
        ((θ₂.naturality (φ.app a)).hom ▷
          ψ.app ((F'' : A ⥤ᵖ B).obj a))) =
      (((θ₁.naturality (φ.app a)).hom ▷
          ψ.app ((F'' : A ⥤ᵖ B).obj a)) ≫
        (((Δ.as.app ((F' : A ⥤ᵖ B).obj a) ▷ G'.map (φ.app a)) ▷
          ψ.app ((F'' : A ⥤ᵖ B).obj a)))) := by
    simpa only [Bicategory.comp_whiskerRight] using hShell
  have hMid : (G.map (φ.app a) ◁
        (Δ.as.app ((F'' : A ⥤ᵖ B).obj a) ▷
          ψ.app ((F'' : A ⥤ᵖ B).obj a)) ≫
        (α_ (G.map (φ.app a)) (θ₂.app ((F'' : A ⥤ᵖ B).obj a))
          (ψ.app ((F'' : A ⥤ᵖ B).obj a))).inv) =
      ((α_ (G.map (φ.app a)) (θ₁.app ((F'' : A ⥤ᵖ B).obj a))
          (ψ.app ((F'' : A ⥤ᵖ B).obj a))).inv ≫
        ((G.map (φ.app a) ◁ Δ.as.app ((F'' : A ⥤ᵖ B).obj a)) ▷
          ψ.app ((F'' : A ⥤ᵖ B).obj a))) :=
    Bicategory.associator_inv_naturality_middle _ _ _
  rw [← Category.assoc, hMid, Category.assoc, hDist]

private theorem delta_pshell_naturality_middle_app_whiskerLeft
    {F F' F'' : Hom A B} {G G' G'' : Hom B C} {θ₁ θ₂ : G ⟶ G'}
    (η₀ : F ⟶ F') (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'')
    (a : A) :
    (G.map (η₀.app a) ◁
        (G.map (φ.app a) ◁
            (Δ.as.app ((F'' : A ⥤ᵖ B).obj a) ▷
              ψ.app ((F'' : A ⥤ᵖ B).obj a)) ≫
          (α_ (G.map (φ.app a)) (θ₂.app ((F'' : A ⥤ᵖ B).obj a))
            (ψ.app ((F'' : A ⥤ᵖ B).obj a))).inv ≫
          ((θ₂.naturality (φ.app a)).hom ▷
            ψ.app ((F'' : A ⥤ᵖ B).obj a)))) =
      (G.map (η₀.app a) ◁
        ((α_ (G.map (φ.app a)) (θ₁.app ((F'' : A ⥤ᵖ B).obj a))
            (ψ.app ((F'' : A ⥤ᵖ B).obj a))).inv ≫
          (((θ₁.naturality (φ.app a)).hom ▷
              ψ.app ((F'' : A ⥤ᵖ B).obj a)) ≫
            (((Δ.as.app ((F' : A ⥤ᵖ B).obj a) ▷ G'.map (φ.app a)) ▷
              ψ.app ((F'' : A ⥤ᵖ B).obj a)))))) := by
  exact congrArg (fun m => G.map (η₀.app a) ◁ m)
    (delta_pshell_naturality_middle_app A B C Δ φ ψ a)

/-- Left-context lift of the right dressed interchanger, at components: the
`congrArg (M ◁ ·)` transport of `interchanger_nat_right_dressed_app` under a
fixed left 1-cell `M`.

`M` targets the split-spine source `G.obj (F.obj a)`, so both the `Γ`-piece
(`G.map₂ (Γ.as.app a) ▷ ·`) and the `Δ`-block (`G.map (ηᵢ.app a) ◁ ·`)
reappear verbatim under one outer `M ◁ ·` spine; all `Γ`/`Δ`/`φ`/`ψ`
endpoints and `a` are as in the dressed base. Closed by a single-fire
`congrArg`, mirroring the `Δ`-shell lift
(`delta_pshell_naturality_middle_app_whiskerLeft`) and the left `hOuter`
discipline. Compositor factors stay opaque; not the
full private `compMapComp_nat_right` assembly. -/
private theorem interchanger_nat_right_dressed_app_whiskerLeft
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {η₁ η₂ : F ⟶ F'} {θ₁ θ₂ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'')
    (a : A) {W : C}
    (M : W ⟶ (G : B ⥤ᵖ C).obj ((F : A ⥤ᵖ B).obj a)) :
    (M ◁ ((G.map₂ (Γ.as.app a) ▷
        (G.map (φ.app a) ≫ (θ₁.app ((F'' : A ⥤ᵖ B).obj a) ≫
          ψ.app ((F'' : A ⥤ᵖ B).obj a)))) ≫
      (G.map (η₂.app a) ◁
        ((G.map (φ.app a) ◁
            (Δ.as.app ((F'' : A ⥤ᵖ B).obj a) ▷
              ψ.app ((F'' : A ⥤ᵖ B).obj a))) ≫
          (α_ (G.map (φ.app a)) (θ₂.app ((F'' : A ⥤ᵖ B).obj a))
            (ψ.app ((F'' : A ⥤ᵖ B).obj a))).inv ≫
          ((θ₂.naturality (φ.app a)).hom ▷
            ψ.app ((F'' : A ⥤ᵖ B).obj a)))))) =
      (M ◁ ((G.map (η₁.app a) ◁
        ((G.map (φ.app a) ◁
            (Δ.as.app ((F'' : A ⥤ᵖ B).obj a) ▷
              ψ.app ((F'' : A ⥤ᵖ B).obj a))) ≫
          (α_ (G.map (φ.app a)) (θ₂.app ((F'' : A ⥤ᵖ B).obj a))
            (ψ.app ((F'' : A ⥤ᵖ B).obj a))).inv ≫
          ((θ₂.naturality (φ.app a)).hom ▷
            ψ.app ((F'' : A ⥤ᵖ B).obj a)))) ≫
        (G.map₂ (Γ.as.app a) ▷
          ((θ₂.app ((F' : A ⥤ᵖ B).obj a) ≫ G'.map (φ.app a)) ≫
            ψ.app ((F'' : A ⥤ᵖ B).obj a))))) := by
  exact congrArg (fun m => M ◁ m)
    (interchanger_nat_right_dressed_app A B C Γ Δ φ ψ a)

/-- Dressed Step1 naturality on the right: `hcompMod (Γ ▷ φ) (Δ ▷ ψ)`
contributes `(A ▷ P₁) ≫ (R₂ ◁ D)` while the compositor first factor is
`(V₂.hom ▷ P₂)`, so raw `pfWhiskerRightVcomp_nat_left` is not contiguous
(`Δ ▷ ψ` changes `P₁` to `P₂` between them). Exchange moves `D` past so the
`hV` run `(A ≫ V₂.hom) ▷ P₂` is contiguous inside this helper. Derived from
`pfWhiskerRightVcomp_nat_left`, `Bicategory.whisker_exchange`,
`Bicategory.comp_whiskerRight`, and associativity (`Category.assoc`) only.

Endpoints: `A := pfWhiskerRightMod G (Γ ▷ φ)`,
`Rᵢ := pfWhiskerRight (ηᵢ ≫ φ) G`, `D := pfWhiskerLeftMod F'' (Δ ▷ ψ)`,
`Pᵢ := pfWhiskerLeft F'' (θᵢ ≫ ψ)`,
`Vᵢ.hom := (pfWhiskerRightVcomp (η := ηᵢ) (η' := φ) (H := G)).hom`,
`x' := pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G`. All `≫`-chains
right-nested (`Category.assoc` orientation); `◁`/`▷` precedence as in the left
helper. Occurrence-valid: the first two LHS factors are the `hcompMod`
`rfl`-split shape (as in the left `hHcomp`) and the third is the `Step1₂.hom`
projection, mirroring `compMapCompStep1_nat_dressed` at the correct variance.
This is not the full
`compMapComp_nat_right` assembly. -/
private theorem compMapCompStep1_nat_dressed_right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    {η₁ η₂ : F ⟶ F'} {θ₁ θ₂ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    (pfWhiskerRightMod G (Γ ▷ φ) ▷ pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
      (pfWhiskerRight (η₂ ≫ φ) G ◁ pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
      ((pfWhiskerRightVcomp (η := η₂) (η' := φ) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ₂ ≫ ψ)) =
    ((pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
      ((pfWhiskerRight η₁ G ≫ pfWhiskerRight φ G) ◁
        pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
      ((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
        pfWhiskerLeft F'' (θ₂ ≫ ψ)) := by
  have hV : pfWhiskerRightMod G (Γ ▷ φ) ≫
        (pfWhiskerRightVcomp (η := η₂) (η' := φ) (H := G)).hom =
      (pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ≫
        pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G :=
    pfWhiskerRightVcomp_nat_left A B C Γ φ G
  have hEx1 : (pfWhiskerRightMod G (Γ ▷ φ) ▷ pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
        (pfWhiskerRight (η₂ ≫ φ) G ◁ pfWhiskerLeftMod F'' (Δ ▷ ψ)) =
      (pfWhiskerRight (η₁ ≫ φ) G ◁ pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
        (pfWhiskerRightMod G (Γ ▷ φ) ▷ pfWhiskerLeft F'' (θ₂ ≫ ψ)) :=
    (Bicategory.whisker_exchange _ _).symm
  have hEx2 : (pfWhiskerRight (η₁ ≫ φ) G ◁ pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
        ((pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ▷
          pfWhiskerLeft F'' (θ₂ ≫ ψ)) =
      (((pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ▷
          pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
        ((pfWhiskerRight η₁ G ≫ pfWhiskerRight φ G) ◁
          pfWhiskerLeftMod F'' (Δ ▷ ψ))) :=
    Bicategory.whisker_exchange _ _
  calc (pfWhiskerRightMod G (Γ ▷ φ) ▷ pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
          (pfWhiskerRight (η₂ ≫ φ) G ◁ pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
          ((pfWhiskerRightVcomp (η := η₂) (η' := φ) (H := G)).hom ▷
            pfWhiskerLeft F'' (θ₂ ≫ ψ))
        = (pfWhiskerRight (η₁ ≫ φ) G ◁ pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
          ((pfWhiskerRightMod G (Γ ▷ φ) ▷ pfWhiskerLeft F'' (θ₂ ≫ ψ)) ≫
            ((pfWhiskerRightVcomp (η := η₂) (η' := φ) (H := G)).hom ▷
              pfWhiskerLeft F'' (θ₂ ≫ ψ))) := by
        rw [← Category.assoc, hEx1, Category.assoc]
      _ = (pfWhiskerRight (η₁ ≫ φ) G ◁ pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
          (((pfWhiskerRightMod G (Γ ▷ φ) ≫
            (pfWhiskerRightVcomp (η := η₂) (η' := φ) (H := G)).hom) ▷
              pfWhiskerLeft F'' (θ₂ ≫ ψ))) := by
        rw [← Bicategory.comp_whiskerRight]
      _ = (pfWhiskerRight (η₁ ≫ φ) G ◁ pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
          (((pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ≫
            (pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G)) ▷
              pfWhiskerLeft F'' (θ₂ ≫ ψ)) := by
        rw [hV]
      _ = (pfWhiskerRight (η₁ ≫ φ) G ◁ pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
          (((pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ▷
              pfWhiskerLeft F'' (θ₂ ≫ ψ)) ≫
            ((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
              pfWhiskerLeft F'' (θ₂ ≫ ψ))) := by
        rw [Bicategory.comp_whiskerRight]
      _ = ((pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ▷
            pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
          ((pfWhiskerRight η₁ G ≫ pfWhiskerRight φ G) ◁
            pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
          ((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
            pfWhiskerLeft F'' (θ₂ ≫ ψ)) := by
        rw [← Category.assoc, hEx2, Category.assoc]

/-- Context lift of the right dressed Step1 into the compositor tail: the
`compMapCompStep1_nat_dressed_right` equation postcomposed with the
`Step1₂ ≪≫ Rest₂` tail `(compMapCompRest A B C η₂ θ₂ φ ψ).hom`.

The middle factor keeps the `M`-left shell
`M := pfWhiskerRight η₁ G ≫ pfWhiskerRight φ G` explicit as `M ◁ D` with
`D := pfWhiskerLeftMod F'' (Δ ▷ ψ)`; the outer shells
`Pᵢ := pfWhiskerLeft F'' (θᵢ ≫ ψ)` and the `Step1.hom` projections
`Vᵢ.hom ▷ Pᵢ` are spelled as in the dressed helper. All `≫`-chains are
right-nested (`Category.assoc` orientation); `◁`/`▷` precedence as in the
left helper. Mirror of the left `hStep1Tail` use inside `compMapComp_nat_left`,
as a component identity in the `compMapComp_nat_right` assembly. This is not the full assembly. -/
private theorem compMapCompStep1_nat_dressed_right_ctx {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    {η₁ η₂ : F ⟶ F'} {θ₁ θ₂ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    (((pfWhiskerRightMod G (Γ ▷ φ) ▷ pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
      (pfWhiskerRight (η₂ ≫ φ) G ◁ pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
      ((pfWhiskerRightVcomp (η := η₂) (η' := φ) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ₂ ≫ ψ))) ≫
      (compMapCompRest A B C η₂ θ₂ φ ψ).hom) =
    ((((pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
      ((pfWhiskerRight η₁ G ≫ pfWhiskerRight φ G) ◁
        pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
      ((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
        pfWhiskerLeft F'' (θ₂ ≫ ψ))) ≫
      (compMapCompRest A B C η₂ θ₂ φ ψ).hom) := by
  have h := compMapCompStep1_nat_dressed_right A B C Γ Δ φ ψ
  have hT := congrArg
    (fun m => m ≫ (compMapCompRest A B C η₂ θ₂ φ ψ).hom) h
  simpa only [Category.assoc] using hT

/-- Shell entry/distribution for the right-variance split block: the passive
`Δ ▷ ψ` shell and the rewritten `Γ`-piece exchange under the fixed
`compMapCompRest` tail `(compMapCompRest A B C η₂ θ₂ φ ψ).hom`.

LHS is the post-Step1 split pair (`(M₁ ◁ D) ≫ (x' ▷ P₂)`) postcomposed with
the `Step1₂ ≪≫ Rest₂` tail; RHS is the exchanged pair (`(x' ▷ P₁) ≫
(M₂ ◁ D)`) under the same tail, exposing the `Γ`-piece first for the
`Rest₂` entry (mirror of the left `hExPassive` use inside
`compMapComp_nat_left`). Endpoints: `Mᵢ := pfWhiskerRight ηᵢ G ≫
pfWhiskerRight φ G`, `D := pfWhiskerLeftMod F'' (Δ ▷ ψ)`,
`x' := pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G`,
`Pᵢ := pfWhiskerLeft F'' (θᵢ ≫ ψ)`. All `≫`-chains right-nested
(`Category.assoc` orientation); `◁`/`▷` precedence as in the left helper.
Closed by single-fire `Bicategory.whisker_exchange` plus `congrArg
(· ≫ Rest₂.hom)` and narrow `simpa only [Category.assoc]` reassociation only.
This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_right_shell_distrib {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    {η₁ η₂ : F ⟶ F'} {θ₁ θ₂ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    ((((pfWhiskerRight η₁ G ≫ pfWhiskerRight φ G) ◁
        pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
      ((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
        pfWhiskerLeft F'' (θ₂ ≫ ψ))) ≫
      (compMapCompRest A B C η₂ θ₂ φ ψ).hom) =
    ((((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
        pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
      ((pfWhiskerRight η₂ G ≫ pfWhiskerRight φ G) ◁
        pfWhiskerLeftMod F'' (Δ ▷ ψ))) ≫
      (compMapCompRest A B C η₂ θ₂ φ ψ).hom) := by
  have hEx : ((((pfWhiskerRight η₁ G ≫ pfWhiskerRight φ G) ◁
        pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
        ((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
          pfWhiskerLeft F'' (θ₂ ≫ ψ)))) =
      ((((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
          pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
        ((pfWhiskerRight η₂ G ≫ pfWhiskerRight φ G) ◁
          pfWhiskerLeftMod F'' (Δ ▷ ψ)))) :=
    Bicategory.whisker_exchange _ _
  have hT := congrArg
    (fun m => m ≫ (compMapCompRest A B C η₂ θ₂ φ ψ).hom) hEx
  simpa only [Category.assoc] using hT

/-- Tail-context chain of the right Step1/shell blocks under one shared `Rest₂.hom`
tail (joint (ii)): the `ctx` RHS leading `V₁.hom ▷ P₁` factor frames the
`shell_distrib` exchange.

LHS is the `ctx` RHS 3-chain (`(V₁.hom ▷ P₁) ≫ (M₁ ◁ D) ≫ (x' ▷ P₂)`)
postcomposed with the `Step1₂ ≪≫ Rest₂` tail
`(compMapCompRest A B C η₂ θ₂ φ ψ).hom` exposed by
`compMapCompCore_hom_split_right`; RHS is the same leading factor framing the
exchanged pair (`(x' ▷ P₁) ≫ (M₂ ◁ D)`) under the same tail, exposing the
`Γ`-piece first for the `Rest₂` entry. Endpoints: `V₁.hom :=
(pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom`,
`Pᵢ := pfWhiskerLeft F'' (θᵢ ≫ ψ)`,
`Mᵢ := pfWhiskerRight ηᵢ G ≫ pfWhiskerRight φ G`,
`D := pfWhiskerLeftMod F'' (Δ ▷ ψ)`,
`x' := pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G`, exactly as in
`compMapCompStep1_nat_dressed_right_ctx` and
`compMapCompRest_right_shell_distrib`. All `≫`-chains right-nested
(`Category.assoc` orientation); `◁`/`▷` precedence as in the dressed helper.
Closed by single-fire `congrArg` over `compMapCompRest_right_shell_distrib`
plus narrow `simpa only [Category.assoc]` reassociation only.
Occurrence-valid: the inner pair matches the `shell_distrib` LHS
factor-by-factor, so the congruence lifts it without reassociating through the
tail. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompStep1_ctx_shell_chain_right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    {η₁ η₂ : F ⟶ F'} {θ₁ θ₂ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    ((((pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
      ((pfWhiskerRight η₁ G ≫ pfWhiskerRight φ G) ◁
        pfWhiskerLeftMod F'' (Δ ▷ ψ)) ≫
      ((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
        pfWhiskerLeft F'' (θ₂ ≫ ψ))) ≫
      (compMapCompRest A B C η₂ θ₂ φ ψ).hom) =
    ((((pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
      ((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
        pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
      ((pfWhiskerRight η₂ G ≫ pfWhiskerRight φ G) ◁
        pfWhiskerLeftMod F'' (Δ ▷ ψ))) ≫
      (compMapCompRest A B C η₂ θ₂ φ ψ).hom) := by
  have hShell := compMapCompRest_right_shell_distrib A B C Γ Δ φ ψ
  have hT := congrArg
    (fun m => ((pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ▷
      pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫ m) hShell
  simpa only [Category.assoc] using hT

/-- `P₁`-split context for the right Step1/shell chain (joint (iii)): the
`F2` Gamma entry occurrence `(x' ▷ P₁)` inside the `compMapCompStep1_ctx_shell_chain_right` RHS is
rewritten into split
`L₁ ≫ l` form under the same `V₁` framing and shared `Rest₂.hom` tail.

LHS is verbatim the `chain` RHS 3-chain (`(V₁.hom ▷ P₁) ≫ (x' ▷ P₁) ≫
(M₂ ◁ D)`) postcomposed with `(compMapCompRest A B C η₂ θ₂ φ ψ).hom`;
RHS replaces only the middle factor by
`(x' ▷ (L₁ ≫ l))`, verbatim the first factor of the `compMapCompRest_hF2GammaLeftRight` LHS.
Endpoints: `V₁.hom :=
(pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom`,
`P₁ := pfWhiskerLeft F'' (θ₁ ≫ ψ)`, `L₁ := pfWhiskerLeft F'' θ₁`,
`l := pfWhiskerLeft F'' ψ`, `x' := pfWhiskerRightMod G Γ ▷
pfWhiskerRight φ G`, `M₂ := pfWhiskerRight η₂ G ≫ pfWhiskerRight φ G`,
`D := pfWhiskerLeftMod F'' (Δ ▷ ψ)`; the inner `P₁ = L₁ ≫ l` step is
literally `pfWhiskerLeft_vcomp F'' θ₁ ψ` (`rfl`). All `≫`-chains
right-nested (`Category.assoc` orientation); `◁`/`▷` precedence as in the
dressed helper. Closed by single-fire `congrArg` over the split pair plus
narrow `simpa only [Category.assoc]` reassociation only. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompStep1_P1_split_ctx_right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    {η₁ η₂ : F ⟶ F'} {θ₁ θ₂ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    ((((pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
      ((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
        pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
      ((pfWhiskerRight η₂ G ≫ pfWhiskerRight φ G) ◁
        pfWhiskerLeftMod F'' (Δ ▷ ψ))) ≫
      (compMapCompRest A B C η₂ θ₂ φ ψ).hom) =
    ((((pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
      ((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
        (pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ)) ≫
      ((pfWhiskerRight η₂ G ≫ pfWhiskerRight φ G) ◁
        pfWhiskerLeftMod F'' (Δ ▷ ψ))) ≫
      (compMapCompRest A B C η₂ θ₂ φ ψ).hom) := rfl

/-- Left whiskering of modifications strictly preserves right whiskering. -/
private theorem pfWhiskerLeftMod_whiskerRight (F : Hom A B) {G G' G'' : Hom B C}
    {θ₁ θ₂ : G ⟶ G'} (Δ : θ₁ ⟶ θ₂) (ψ : G' ⟶ G'') :
    pfWhiskerLeftMod F (Δ ▷ ψ) = pfWhiskerLeftMod F Δ ▷ pfWhiskerLeft F ψ := by
  ext a
  rfl

/-- `D`-split context for the right Step1/shell chain (joint (iii), Δ-side):
the dressed `D := pfWhiskerLeftMod F'' (Δ ▷ ψ)` third factor of the
`compMapCompStep1_P1_split_ctx_right` RHS is rewritten into split
`modΔ ▷ l` form under the same `V₁` framing and shared `Rest₂.hom` tail.

LHS is verbatim the `P₁`-split RHS 3-chain (`(V₁.hom ▷ P₁) ≫ (x' ▷ (L₁ ≫ l)) ≫
(M₂ ◁ D)`) postcomposed with `(compMapCompRest A B C η₂ θ₂ φ ψ).hom`;
RHS replaces only the third factor by `(M₂ ◁ (modΔ ▷ l))`, verbatim the first
factor of the `compMapCompRest_hF2DeltaRightRight` LHS. Endpoints:
`V₁.hom := (pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom`,
`P₁ := pfWhiskerLeft F'' (θ₁ ≫ ψ)`, `L₁ := pfWhiskerLeft F'' θ₁`,
`l := pfWhiskerLeft F'' ψ`, `x' := pfWhiskerRightMod G Γ ▷
pfWhiskerRight φ G`, `M₂ := pfWhiskerRight η₂ G ≫ pfWhiskerRight φ G`,
`D := pfWhiskerLeftMod F'' (Δ ▷ ψ)`,
`modΔ := pfWhiskerLeftMod F'' Δ`; the inner `D = modΔ ▷ l` step is
literally `pfWhiskerLeftMod_whiskerRight F'' Δ ψ`. All `≫`-chains
right-nested (`Category.assoc` orientation); `◁`/`▷` precedence as in the
dressed helper. Closed by single-fire `congrArg` over the split pair plus
narrow `simpa only [Category.assoc]` reassociation only, mirroring
`compMapCompStep1_P1_split_ctx_right` at the Δ variance. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompStep1_D_split_ctx_right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    {η₁ η₂ : F ⟶ F'} {θ₁ θ₂ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    ((((pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
      ((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
        (pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ)) ≫
      ((pfWhiskerRight η₂ G ≫ pfWhiskerRight φ G) ◁
        pfWhiskerLeftMod F'' (Δ ▷ ψ))) ≫
      (compMapCompRest A B C η₂ θ₂ φ ψ).hom) =
    ((((pfWhiskerRightVcomp (η := η₁) (η' := φ) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
      ((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
        (pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ)) ≫
      ((pfWhiskerRight η₂ G ≫ pfWhiskerRight φ G) ◁
        (pfWhiskerLeftMod F'' Δ ▷ pfWhiskerLeft F'' ψ))) ≫
      (compMapCompRest A B C η₂ θ₂ φ ψ).hom) := by
  rw [pfWhiskerLeftMod_whiskerRight A B C F'' Δ ψ]
  rfl

/-- The five-factor suffix of `compMapCompRest` after its first associator.
Naming this equivalence keeps the right-variance `F2` Delta/Gamma lifts opaque
and prevents repeated elaboration of the unchanged post-`F2` word. -/
private def compMapCompRestAfterF2Right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (eta2 : F ⟶ F') (theta2 : G ⟶ G') (phi : F' ⟶ F'') (psi : G' ⟶ G'') :=
  whiskerLeftIso (pfWhiskerRight eta2 G)
      (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta2)
        (pfWhiskerLeft F'' psi)).symm ≪≫
    whiskerLeftIso (pfWhiskerRight eta2 G)
      (whiskerRightIso (interchanger phi theta2) (pfWhiskerLeft F'' psi)) ≪≫
    (α_ (pfWhiskerRight eta2 G)
      (pfWhiskerLeft F' theta2 ≫ pfWhiskerRight phi G')
      (pfWhiskerLeft F'' psi)).symm ≪≫
    (whiskerRightIso
      (α_ (pfWhiskerRight eta2 G) (pfWhiskerLeft F' theta2)
        (pfWhiskerRight phi G'))
      (pfWhiskerLeft F'' psi)).symm ≪≫
    α_ (pfWhiskerRight eta2 G ≫ pfWhiskerLeft F' theta2)
      (pfWhiskerRight phi G') (pfWhiskerLeft F'' psi)

/-- The four-factor suffix of `compMapCompRest` after its first two
associators (`F2` and `F3`). -/
private def compMapCompRestAfterF3Right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (eta2 : F ⟶ F') (theta2 : G ⟶ G') (phi : F' ⟶ F'') (psi : G' ⟶ G'') :=
  whiskerLeftIso (pfWhiskerRight eta2 G)
      (whiskerRightIso (interchanger phi theta2) (pfWhiskerLeft F'' psi)) ≪≫
    (α_ (pfWhiskerRight eta2 G)
      (pfWhiskerLeft F' theta2 ≫ pfWhiskerRight phi G')
      (pfWhiskerLeft F'' psi)).symm ≪≫
    (whiskerRightIso
      (α_ (pfWhiskerRight eta2 G) (pfWhiskerLeft F' theta2)
        (pfWhiskerRight phi G'))
      (pfWhiskerLeft F'' psi)).symm ≪≫
    α_ (pfWhiskerRight eta2 G ≫ pfWhiskerLeft F' theta2)
      (pfWhiskerRight phi G') (pfWhiskerLeft F'' psi)

/-- The three-factor suffix of `compMapCompRest` after the interchanger
factor `F4`. -/
private def compMapCompRestAfterF4Right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (eta2 : F ⟶ F') (theta2 : G ⟶ G') (phi : F' ⟶ F'') (psi : G' ⟶ G'') :=
  (α_ (pfWhiskerRight eta2 G)
      (pfWhiskerLeft F' theta2 ≫ pfWhiskerRight phi G')
      (pfWhiskerLeft F'' psi)).symm ≪≫
    (whiskerRightIso
      (α_ (pfWhiskerRight eta2 G) (pfWhiskerLeft F' theta2)
        (pfWhiskerRight phi G'))
      (pfWhiskerLeft F'' psi)).symm ≪≫
    α_ (pfWhiskerRight eta2 G ≫ pfWhiskerLeft F' theta2)
      (pfWhiskerRight phi G') (pfWhiskerLeft F'' psi)

/-- The two-factor suffix of `compMapCompRest` after `F5`. -/
private def compMapCompRestAfterF5Right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (eta2 : F ⟶ F') (theta2 : G ⟶ G') (phi : F' ⟶ F'') (psi : G' ⟶ G'') :=
  (whiskerRightIso
      (α_ (pfWhiskerRight eta2 G) (pfWhiskerLeft F' theta2)
        (pfWhiskerRight phi G'))
      (pfWhiskerLeft F'' psi)).symm ≪≫
    α_ (pfWhiskerRight eta2 G ≫ pfWhiskerLeft F' theta2)
      (pfWhiskerRight phi G') (pfWhiskerLeft F'' psi)

/-- The final `F7` factor of `compMapCompRest`, after `F6`. -/
private def compMapCompRestAfterF6Right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (eta2 : F ⟶ F') (theta2 : G ⟶ G') (phi : F' ⟶ F'') (psi : G' ⟶ G'') :=
  α_ (pfWhiskerRight eta2 G ≫ pfWhiskerLeft F' theta2)
    (pfWhiskerRight phi G') (pfWhiskerLeft F'' psi)

/-- Head split of the right `Rest₂` hom: expose its first associator with
`P₂ := pfWhiskerLeft F'' (θ₂ ≫ ψ)` rewritten to the strict composite
`pfWhiskerLeft F'' θ₂ ≫ pfWhiskerLeft F'' ψ`, while keeping the remaining
five `Rest₂` isomorphisms folded as one suffix.

This is the exact head needed after `compMapCompStep1_D_split_ctx_right`:
the preceding factor is the left-hand factor of
`compMapCompRest_hF2DeltaRightRight`, and the exposed associator is its
right-hand factor. The split is only `pfWhiskerLeft_vcomp`; no compositor
factor or public law is unfolded. -/
private theorem compMapCompRest_hom_head_split_right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (eta2 : F ⟶ F') (theta2 : G ⟶ G') (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (compMapCompRest A B C eta2 theta2 phi psi).hom =
      (α_ (pfWhiskerRight eta2 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta2 ≫ pfWhiskerLeft F'' psi)).hom ≫
      (compMapCompRestAfterF2Right A B C eta2 theta2 phi psi).hom := by
  simp only [compMapCompRest, compMapCompRestAfterF2Right, Iso.trans_hom,
    pfWhiskerLeft_vcomp]
  rfl

/-- Head split of the post-`F2` suffix: expose
`F3₂ = X₂ ◁ (α_ Y L₂ l).inv` and keep `F4`--`F7` folded. -/
private theorem compMapCompRestAfterF2_hom_head_split_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    (eta2 : F ⟶ F') (theta2 : G ⟶ G') (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (compMapCompRestAfterF2Right A B C eta2 theta2 phi psi).hom =
      (pfWhiskerRight eta2 G ◁
        (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta2)
          (pfWhiskerLeft F'' psi)).inv) ≫
      (compMapCompRestAfterF3Right A B C eta2 theta2 phi psi).hom := by
  simp only [compMapCompRestAfterF2Right, compMapCompRestAfterF3Right,
    Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]

/-- Head split of the post-`F3` suffix: expose the shelled interchanger
`F4₂` and keep `F5`--`F7` folded. -/
private theorem compMapCompRestAfterF3_hom_head_split_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    (eta2 : F ⟶ F') (theta2 : G ⟶ G') (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (compMapCompRestAfterF3Right A B C eta2 theta2 phi psi).hom =
      (pfWhiskerRight eta2 G ◁
        ((interchanger phi theta2).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF4Right A B C eta2 theta2 phi psi).hom := by
  simp only [compMapCompRestAfterF3Right, compMapCompRestAfterF4Right,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

/-- Head split of the post-`F4` suffix: expose inverse associator `F5₂` and
keep `F6`--`F7` folded. -/
private theorem compMapCompRestAfterF4_hom_head_split_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    (eta2 : F ⟶ F') (theta2 : G ⟶ G') (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (compMapCompRestAfterF4Right A B C eta2 theta2 phi psi).hom =
      (α_ (pfWhiskerRight eta2 G)
        (pfWhiskerLeft F' theta2 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      (compMapCompRestAfterF5Right A B C eta2 theta2 phi psi).hom := by
  simp only [compMapCompRestAfterF4Right, compMapCompRestAfterF5Right,
    Iso.trans_hom, Iso.symm_hom]

/-- Head split of the post-`F5` suffix: expose shelled inverse associator
`F6₂` and retain the final `F7₂` factor. -/
private theorem compMapCompRestAfterF5_hom_head_split_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    (eta2 : F ⟶ F') (theta2 : G ⟶ G') (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (compMapCompRestAfterF5Right A B C eta2 theta2 phi psi).hom =
      ((α_ (pfWhiskerRight eta2 G) (pfWhiskerLeft F' theta2)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (compMapCompRestAfterF6Right A B C eta2 theta2 phi psi).hom := by
  simp only [compMapCompRestAfterF5Right, compMapCompRestAfterF6Right,
    Iso.trans_hom, Iso.symm_hom, whiskerRightIso_inv]

/-- Exact `V₁`-framed lift of `compMapCompRest_hom_head_split_right`.

The left side is verbatim the `D`-split context produced by
`compMapCompStep1_D_split_ctx_right`. The right side exposes the `F2₂`
associator immediately after the split Delta factor, leaving the post-`F2₂`
suffix folded. Thus `compMapCompRest_hF2DeltaRightRight_tail` can fire in the
next assembly step without unfolding the suffix or changing association
elsewhere. -/
private theorem compMapCompStep1_D_split_Rest_head_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    ((((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      ((pfWhiskerRightMod G Gamma ▷ pfWhiskerRight phi G) ▷
        (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)) ≫
      ((pfWhiskerRight eta2 G ≫ pfWhiskerRight phi G) ◁
        (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi))) ≫
      (compMapCompRest A B C eta2 theta2 phi psi).hom) =
    ((((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      ((pfWhiskerRightMod G Gamma ▷ pfWhiskerRight phi G) ▷
        (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)) ≫
      ((pfWhiskerRight eta2 G ≫ pfWhiskerRight phi G) ◁
        (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi))) ≫
      (α_ (pfWhiskerRight eta2 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta2 ≫ pfWhiskerLeft F'' psi)).hom ≫
      (compMapCompRestAfterF2Right A B C eta2 theta2 phi psi).hom) := by
  rw [compMapCompRest_hom_head_split_right A B C eta2 theta2 phi psi]
  rfl

private theorem compMapCompStep1_hom_shell_exit_right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (η₂ : F ⟶ F') (θ₂ : G ⟶ G') (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    (compMapCompStep1 A B C η₂ θ₂ φ ψ).hom =
      ((pfWhiskerRightVcomp (η := η₂) (η' := φ) (H := G)).hom ▷
        pfWhiskerLeft F'' (θ₂ ≫ ψ)) := by
  simp only [compMapCompStep1, whiskerRightIso_hom]

private theorem compMapCompStep1_inv_shell_exit_right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (η₂ : F ⟶ F') (θ₂ : G ⟶ G') (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    (compMapCompStep1 A B C η₂ θ₂ φ ψ).inv =
      ((pfWhiskerRightVcomp (η := η₂) (η' := φ) (H := G)).inv ▷
        pfWhiskerLeft F'' (θ₂ ≫ ψ)) := by
  simp only [compMapCompStep1, whiskerRightIso_inv]

/-- Right `Rest₂` pentagon run:
direct analogue of the left `hPent`, proved by the same Mathlib lemma
with the same orientation.

`Rest₂` is `compMapCompRest A B C η₂ θ₂ φ ψ` with varying first pair
(`η₂`, `θ₂`) and fixed second pair (`φ`, `ψ`). Using
`X₂ := pfWhiskerRight η₂ G`, `Y := pfWhiskerRight φ G`,
`L₂ := pfWhiskerLeft F'' θ₂`, `l := pfWhiskerLeft F'' ψ`, this fires
forward on the `F2₂`-adjacent triple before any `Iso.hom_inv_id`
cancellation of the neighboring hom/inv pair, preserving the left
ordering constraint. The right-hand pair is exactly split-form
`F2₂.hom ≫ F3₂.hom` (`F2₂.hom = (α_ X₂ Y (L₂ ≫ l)).hom` split via
`pfWhiskerLeft_vcomp`; `F3₂` is the `X₂ ◁ (α_ Y L₂ l).inv` partner,
out of scope here).

Endpoints: `(η₂ : F ⟶ F')`, `(θ₂ : G ⟶ G')`, `(φ : F' ⟶ F'')`,
`(ψ : G' ⟶ G'')`; `G` is the unprimed `Hom B C` base from
`{G G' G''}`. All `≫`-chains right-nested (`Category.assoc`
orientation); `◁`/`▷` precedence as in the left helper. Closed by
single-fire `Bicategory.pentagon_inv_hom_hom_hom_inv`. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hPentRight {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (η₂ : F ⟶ F') (θ₂ : G ⟶ G') (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    (α_ (pfWhiskerRight η₂ G ≫ pfWhiskerRight φ G)
      (pfWhiskerLeft F'' θ₂) (pfWhiskerLeft F'' ψ)).inv ≫
      (α_ (pfWhiskerRight η₂ G) (pfWhiskerRight φ G)
        (pfWhiskerLeft F'' θ₂)).hom ▷ pfWhiskerLeft F'' ψ ≫
      (α_ (pfWhiskerRight η₂ G)
        (pfWhiskerRight φ G ≫ pfWhiskerLeft F'' θ₂)
        (pfWhiskerLeft F'' ψ)).hom =
    (α_ (pfWhiskerRight η₂ G) (pfWhiskerRight φ G)
      (pfWhiskerLeft F'' θ₂ ≫ pfWhiskerLeft F'' ψ)).hom ≫
      pfWhiskerRight η₂ G ◁
        (α_ (pfWhiskerRight φ G) (pfWhiskerLeft F'' θ₂)
          (pfWhiskerLeft F'' ψ)).inv :=
  Bicategory.pentagon_inv_hom_hom_hom_inv _ _ _ _

/-- Tail-parametric lift of the right `Rest₂` pentagon run
(joint (iv), first pentagon lift): the bare `compMapCompRest_hPentRight`
equation postcomposed with the remaining `Rest` tail.

The occurrence is right-associated (`P ≫ pent ≫ tail`), so the closed bare
run is not a syntactic subterm; postcomposing it with `tail` and
reassociating closes the goal. The run is bare (no `▷ l` shell beyond the
pentagon's own middle `(α_ X₂ Y L₂).hom ▷ l` factor, per the bare run):
it fires forward on the `F2₂`-adjacent triple at the post-move first pair
(`η₂`, `θ₂`) with fixed second pair (`φ`, `ψ`), taking no `Γ`/`Δ`
modification argument.

Endpoints: `(η₂ : F ⟶ F')`, `(θ₂ : G ⟶ G')`, `(φ : F' ⟶ F'')`,
`(ψ : G' ⟶ G'')`; `G` is the unprimed `Hom B C` base. `{X} (tail : … ⟶ X)`
parameterizes the exact remaining `Rest` tail (post-pentagon remainder,
instantiated at assembly) with a fully typed 1-cell target: the bare-RHS
target `X₂ ≫ ((Y ≫ L₂) ≫ l)`, which carries `η₂`/`θ₂` since the pentagon
fires at the post-move first pair (the independent endpoint pin
distinguishing this lift from the `F2`/`F5`/`F6`/`F7` mixed- and
held-index tails). All `≫`-chains right-nested (`Category.assoc`
orientation); `◁` is right-associative, `▷` left-associative, as in
the bare run. Closed by single-fire `congrArg (· ≫ tail)` over the
bare run plus narrow `simpa only [Category.assoc]` reassociation only.
This is not the full
private `compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hPentRight_tail {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (η₂ : F ⟶ F') (θ₂ : G ⟶ G') (φ : F' ⟶ F'') (ψ : G' ⟶ G'')
    {X} (tail : (pfWhiskerRight η₂ G ≫
      ((pfWhiskerRight φ G ≫ pfWhiskerLeft F'' θ₂) ≫
        pfWhiskerLeft F'' ψ)) ⟶ X) :
    ((α_ (pfWhiskerRight η₂ G ≫ pfWhiskerRight φ G)
      (pfWhiskerLeft F'' θ₂) (pfWhiskerLeft F'' ψ)).inv ≫
      (α_ (pfWhiskerRight η₂ G) (pfWhiskerRight φ G)
        (pfWhiskerLeft F'' θ₂)).hom ▷ pfWhiskerLeft F'' ψ ≫
      (α_ (pfWhiskerRight η₂ G)
        (pfWhiskerRight φ G ≫ pfWhiskerLeft F'' θ₂)
        (pfWhiskerLeft F'' ψ)).hom ≫
      tail) =
    ((α_ (pfWhiskerRight η₂ G) (pfWhiskerRight φ G)
      (pfWhiskerLeft F'' θ₂ ≫ pfWhiskerLeft F'' ψ)).hom ≫
      pfWhiskerRight η₂ G ◁
        (α_ (pfWhiskerRight φ G) (pfWhiskerLeft F'' θ₂)
          (pfWhiskerLeft F'' ψ)).inv ≫
      tail) := by
  have h := congrArg (· ≫ tail)
    (compMapCompRest_hPentRight A B C η₂ θ₂ φ ψ)
  simpa only [Category.assoc] using h

/-- Right `Rest₂` `F2₂` Gamma associator run: moves `Γ` past `F2₂`
via left orientation, with the `Δ`-side held at `θ₁`.

The first left-hand factor is exactly the shell-exposed
`(x' ▷ P₁)` pair from `compMapCompRest_right_shell_distrib` with
`x' := pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G` and
`P₁ := pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ`.

Endpoints: `{η₁ η₂ : F ⟶ F'}`, `{θ₁ : G ⟶ G'}`,
`(Γ : η₁ ⟶ η₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the
unprimed `Hom B C` base. All `≫`-chains right-nested; `◁`/`▷`
precedence as in the left helper. Closed by single-fire
`Bicategory.associator_naturality_left`. Compositor factors untouched;
This is not the full private `compMapComp_nat_right`
assembly. -/
private theorem compMapCompRest_hF2GammaLeftRight {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {η₁ η₂ : F ⟶ F'} {θ₁ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    ((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
      (pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ)) ≫
      (α_ (pfWhiskerRight η₂ G) (pfWhiskerRight φ G)
        (pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ)).hom =
    (α_ (pfWhiskerRight η₁ G) (pfWhiskerRight φ G)
      (pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ)).hom ≫
      pfWhiskerRightMod G Γ ▷
        (pfWhiskerRight φ G ≫
          (pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ)) :=
  Bicategory.associator_naturality_left _ _ _

/-- Tail-parametric lift of the right `Rest₂` `F2₂` Gamma associator run
(joint (iv), first lift): the bare `compMapCompRest_hF2GammaLeftRight`
equation postcomposed with the remaining `Rest` tail.

The occurrence is right-associated (`P ≫ F2 ≫ tail`), so the closed bare
run is not a syntactic subterm; postcomposing it with `tail` and
reassociating closes the goal. The first factor
(`(x' ▷ (L₁ ≫ l))` with `x' := pfWhiskerRightMod G Γ ▷
pfWhiskerRight φ G`, `L₁ := pfWhiskerLeft F'' θ₁`,
`l := pfWhiskerLeft F'' ψ`) is verbatim the middle factor exposed by the
`compMapCompStep1_P1_split_ctx_right` RHS, i.e. the `F2` Gamma
entry.

Endpoints: `{η₁ η₂ : F ⟶ F'}`, `{θ₁ : G ⟶ G'}`,
`(Γ : η₁ ⟶ η₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the
unprimed `Hom B C` base. `{X} (tail : … ⟶ X)` parameterizes the exact
remaining `Rest` tail (post-`F2` remainder, instantiated at assembly)
with a fully typed 1-cell target. All `≫`-chains right-nested
(`Category.assoc` orientation); `◁` is right-associative, `▷`
left-associative, as in the bare run. Closed by single-fire
`congrArg (· ≫ tail)` over the bare run plus narrow
`simpa only [Category.assoc]` reassociation only. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF2GammaLeftRight_tail {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {η₁ η₂ : F ⟶ F'} {θ₁ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'')
    {X} (tail : (pfWhiskerRight η₂ G ≫ (pfWhiskerRight φ G ≫
      (pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ))) ⟶ X) :
    (((pfWhiskerRightMod G Γ ▷ pfWhiskerRight φ G) ▷
      (pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ)) ≫
      (α_ (pfWhiskerRight η₂ G) (pfWhiskerRight φ G)
        (pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ)).hom ≫
      tail) =
    ((α_ (pfWhiskerRight η₁ G) (pfWhiskerRight φ G)
      (pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ)).hom ≫
      pfWhiskerRightMod G Γ ▷
        (pfWhiskerRight φ G ≫
          (pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ)) ≫
      tail) := by
  have h := congrArg (· ≫ tail)
    (compMapCompRest_hF2GammaLeftRight A B C Γ φ ψ)
  simpa only [Category.assoc] using h

/-- Right `Rest₂` `F2₂` Delta associator run: moves `Δ` past `F2₂`
via right orientation, with the `Γ`-side held at `η₂`.

The left-hand occurrence uses the `Δ ▷ ψ` shell exit to rewrite `D := pfWhiskerLeftMod F'' (Δ ▷ ψ)`
into
`(modΔ ▷ l)` form.

Endpoints: `{θ₁ θ₂ : G ⟶ G'}`, `(η₂ : F ⟶ F')`,
`(Δ : θ₁ ⟶ θ₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the
unprimed `Hom B C` base. All `≫`-chains right-nested (`Category.assoc`
orientation); `◁` is right-associative, `▷` left-associative, as in
the left helper. Closed by single-fire
`Bicategory.associator_naturality_right`. Compositor factors untouched;
This is not the full private `compMapComp_nat_right`
assembly. -/
private theorem compMapCompRest_hF2DeltaRightRight {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {θ₁ θ₂ : G ⟶ G'}
    (η₂ : F ⟶ F') (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    ((pfWhiskerRight η₂ G ≫ pfWhiskerRight φ G) ◁
      (pfWhiskerLeftMod F'' Δ ▷ pfWhiskerLeft F'' ψ)) ≫
      (α_ (pfWhiskerRight η₂ G) (pfWhiskerRight φ G)
        (pfWhiskerLeft F'' θ₂ ≫ pfWhiskerLeft F'' ψ)).hom =
    (α_ (pfWhiskerRight η₂ G) (pfWhiskerRight φ G)
      (pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ)).hom ≫
      pfWhiskerRight η₂ G ◁ pfWhiskerRight φ G ◁
        (pfWhiskerLeftMod F'' Δ ▷ pfWhiskerLeft F'' ψ) :=
  Bicategory.associator_naturality_right _ _ _

/-- Tail-parametric lift of the right `Rest₂` `F2₂` Delta associator run: the bare
`compMapCompRest_hF2DeltaRightRight`
equation postcomposed with the remaining `Rest` tail.

The occurrence is right-associated (`P ≫ F2 ≫ tail`), so the closed bare
run is not a syntactic subterm; postcomposing it with `tail` and
reassociating closes the goal. The split `modΔ ▷ l` occurrence
(`pfWhiskerLeftMod F'' Δ ▷ pfWhiskerLeft F'' ψ`) is verbatim the bare
run's, wired at assembly through the `pfWhiskerLeftMod_whiskerRight`
exit from the dressed `D := pfWhiskerLeftMod F'' (Δ ▷ ψ)` chain factor.

Endpoints: `{θ₁ θ₂ : G ⟶ G'}`, `(η₂ : F ⟶ F')`,
`(Δ : θ₁ ⟶ θ₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the
unprimed `Hom B C` base. `{X} (tail : … ⟶ X)` parameterizes the exact
remaining `Rest` tail (post-`F2` remainder, instantiated at assembly)
with a fully typed 1-cell target: the bare-RHS target, which carries
`θ₂` since `Δ` has moved past `F2`. All `≫`-chains right-nested
(`Category.assoc` orientation); `◁` is right-associative, `▷`
left-associative, as in the bare run. Closed by single-fire
`congrArg (· ≫ tail)` over the bare run plus narrow
`simpa only [Category.assoc]` reassociation only. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF2DeltaRightRight_tail {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {θ₁ θ₂ : G ⟶ G'}
    (η₂ : F ⟶ F') (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'')
    {X} (tail : (pfWhiskerRight η₂ G ≫ (pfWhiskerRight φ G ≫
      (pfWhiskerLeft F'' θ₂ ≫ pfWhiskerLeft F'' ψ))) ⟶ X) :
    (((pfWhiskerRight η₂ G ≫ pfWhiskerRight φ G) ◁
      (pfWhiskerLeftMod F'' Δ ▷ pfWhiskerLeft F'' ψ)) ≫
      (α_ (pfWhiskerRight η₂ G) (pfWhiskerRight φ G)
        (pfWhiskerLeft F'' θ₂ ≫ pfWhiskerLeft F'' ψ)).hom ≫
      tail) =
    ((α_ (pfWhiskerRight η₂ G) (pfWhiskerRight φ G)
      (pfWhiskerLeft F'' θ₁ ≫ pfWhiskerLeft F'' ψ)).hom ≫
      pfWhiskerRight η₂ G ◁ pfWhiskerRight φ G ◁
        (pfWhiskerLeftMod F'' Δ ▷ pfWhiskerLeft F'' ψ) ≫
      tail) := by
  have h := congrArg (· ≫ tail)
    (compMapCompRest_hF2DeltaRightRight A B C η₂ Δ φ ψ)
  simpa only [Category.assoc] using h

/-- `V₁`/Gamma-prefix lift of the right `F2₂` Delta run, instantiated at
the opaque post-`F2` suffix of `Rest₂`.

The left side is exactly the exposed side of
`compMapCompStep1_D_split_Rest_head_ctx_right`. Moving Delta through `F2₂`
produces the right side, where the retained Gamma factor is immediately
followed by the `theta1`-indexed `F2₂` associator. This is the contiguous
entry required by `compMapCompRest_hF2GammaLeftRight_tail`; the suffix remains
opaque throughout. -/
private theorem compMapCompRest_hF2DeltaRightRight_tail_V1
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    ((((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      ((pfWhiskerRightMod G Gamma ▷ pfWhiskerRight phi G) ▷
        (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)) ≫
      ((pfWhiskerRight eta2 G ≫ pfWhiskerRight phi G) ◁
        (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi))) ≫
      (α_ (pfWhiskerRight eta2 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta2 ≫ pfWhiskerLeft F'' psi)).hom ≫
      (compMapCompRestAfterF2Right A B C eta2 theta2 phi psi).hom) =
    ((((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      ((pfWhiskerRightMod G Gamma ▷ pfWhiskerRight phi G) ▷
        (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi))) ≫
      (α_ (pfWhiskerRight eta2 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta2 G ◁ pfWhiskerRight phi G ◁
        (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF2Right A B C eta2 theta2 phi psi).hom) := by
  have hDelta := compMapCompRest_hF2DeltaRightRight_tail A B C eta2 Delta phi psi
    (compMapCompRestAfterF2Right A B C eta2 theta2 phi psi).hom
  let P := (pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
    pfWhiskerLeft F'' (theta1 ≫ psi)
  let Q := (pfWhiskerRightMod G Gamma ▷ pfWhiskerRight phi G) ▷
    (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)
  let D := (pfWhiskerRight eta2 G ≫ pfWhiskerRight phi G) ◁
    (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi)
  let F2₂ := (α_ (pfWhiskerRight eta2 G) (pfWhiskerRight phi G)
    (pfWhiskerLeft F'' theta2 ≫ pfWhiskerLeft F'' psi)).hom
  let F2₁ := (α_ (pfWhiskerRight eta2 G) (pfWhiskerRight phi G)
    (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)).hom
  let D' := pfWhiskerRight eta2 G ◁ pfWhiskerRight phi G ◁
    (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi)
  let T := (compMapCompRestAfterF2Right A B C eta2 theta2 phi psi).hom
  change (D ≫ F2₂ ≫ T) = (F2₁ ≫ D' ≫ T) at hDelta
  have hLifted := congrArg (fun m => (P ≫ Q) ≫ m) hDelta
  change ((P ≫ (Q ≫ D)) ≫ (F2₂ ≫ T)) =
    (P ≫ Q) ≫ (F2₁ ≫ (D' ≫ T))
  calc
    _ = ((P ≫ Q) ≫ D) ≫ (F2₂ ≫ T) :=
      congrArg (· ≫ (F2₂ ≫ T)) (Category.assoc P Q D).symm
    _ = (P ≫ Q) ≫ (D ≫ (F2₂ ≫ T)) := Category.assoc _ _ _
    _ = (P ≫ Q) ≫ (F2₁ ≫ (D' ≫ T)) := hLifted

/-- `V₁`-prefix lift of the right `F2₂` Gamma run, with the Delta-output
factor and opaque post-`F2` suffix retained as its tail.

The left side is exactly the output of
`compMapCompRest_hF2DeltaRightRight_tail_V1`. Moving Gamma through the
`theta1`-indexed `F2₂` associator leaves a leading `eta1`-indexed
associator followed by the Gamma and Delta output factors. This completes the
two-variable `F2` block without unfolding the post-`F2` suffix. -/
private theorem compMapCompRest_hF2GammaLeftRight_tail_V1
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    ((((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      ((pfWhiskerRightMod G Gamma ▷ pfWhiskerRight phi G) ▷
        (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi))) ≫
      (α_ (pfWhiskerRight eta2 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta2 G ◁ pfWhiskerRight phi G ◁
        (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF2Right A B C eta2 theta2 phi psi).hom) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRightMod G Gamma ▷
        (pfWhiskerRight phi G ≫
          (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi))) ≫
      (pfWhiskerRight eta2 G ◁ pfWhiskerRight phi G ◁
        (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF2Right A B C eta2 theta2 phi psi).hom) := by
  have hGamma := compMapCompRest_hF2GammaLeftRight_tail A B C Gamma phi psi
    ((pfWhiskerRight eta2 G ◁ pfWhiskerRight phi G ◁
        (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF2Right A B C eta2 theta2 phi psi).hom)
  let P := (pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
    pfWhiskerLeft F'' (theta1 ≫ psi)
  let Q := (pfWhiskerRightMod G Gamma ▷ pfWhiskerRight phi G) ▷
    (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)
  let F2₂ := (α_ (pfWhiskerRight eta2 G) (pfWhiskerRight phi G)
    (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)).hom
  let F2₁ := (α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
    (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)).hom
  let Q' := pfWhiskerRightMod G Gamma ▷
    (pfWhiskerRight phi G ≫
      (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi))
  let R := pfWhiskerRight eta2 G ◁ pfWhiskerRight phi G ◁
    (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi)
  let T := (compMapCompRestAfterF2Right A B C eta2 theta2 phi psi).hom
  change (Q ≫ F2₂ ≫ R ≫ T) = (F2₁ ≫ Q' ≫ R ≫ T) at hGamma
  have hLifted := congrArg (fun m => P ≫ m) hGamma
  change ((P ≫ Q) ≫ (F2₂ ≫ (R ≫ T))) =
    P ≫ (F2₁ ≫ (Q' ≫ (R ≫ T)))
  calc
    _ = P ≫ (Q ≫ (F2₂ ≫ (R ≫ T))) := Category.assoc _ _ _
    _ = P ≫ (F2₁ ≫ (Q' ≫ (R ≫ T))) := hLifted

/-- Expose the `F3₂` head under the completed two-variable `F2` block.

The left side is the output of
`compMapCompRest_hF2GammaLeftRight_tail_V1`; the right side changes only the
opaque suffix into `F3₂ ≫ (F4--F7)₂`. The resulting mixed-index block
is the next exact assembly boundary:
`F2₁ ≫ GammaOut ≫ DeltaOut ≫ F3₂`. The existing pentagon lemma needs
same-index contiguous `F2ᵢ ≫ F3ᵢ`, so it cannot fire until the two output
factors are transported through `F3` (possibly jointly with the component
`F4` bridge). -/
private theorem compMapCompRest_F3_head_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRightMod G Gamma ▷
        (pfWhiskerRight phi G ≫
          (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi))) ≫
      (pfWhiskerRight eta2 G ◁ pfWhiskerRight phi G ◁
        (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF2Right A B C eta2 theta2 phi psi).hom) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRightMod G Gamma ▷
        (pfWhiskerRight phi G ≫
          (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi))) ≫
      (pfWhiskerRight eta2 G ◁ pfWhiskerRight phi G ◁
        (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta2)
          (pfWhiskerLeft F'' psi)).inv) ≫
      (compMapCompRestAfterF3Right A B C eta2 theta2 phi psi).hom) := by
  rw [compMapCompRestAfterF2_hom_head_split_right A B C eta2 theta2 phi psi]

/-- Mixed-index naturality of `F3 = X ◁ (α_ Y L l).inv`.

Delta first crosses the inner inverse associator by
`associator_inv_naturality_middle`; Gamma then crosses the resulting
left-whiskered `F3` cell by `whisker_exchange`. The source indices are
`(eta1, theta1)`, the intermediate indices `(eta2, theta1)`, and the target
indices `(eta2, theta2)`. -/
private theorem compMapCompRest_F3_mixed_naturality_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (pfWhiskerRightMod G Gamma ▷
        (pfWhiskerRight phi G ≫
          (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi))) ≫
      (pfWhiskerRight eta2 G ◁ pfWhiskerRight phi G ◁
        (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta2)
          (pfWhiskerLeft F'' psi)).inv) =
    (pfWhiskerRight eta1 G ◁
        (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta1)
          (pfWhiskerLeft F'' psi)).inv) ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
          pfWhiskerLeft F'' psi)) := by
  have hDeltaInner :
      (pfWhiskerRight phi G ◁
          (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi)) ≫
        (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta2)
          (pfWhiskerLeft F'' psi)).inv =
      (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta1)
          (pfWhiskerLeft F'' psi)).inv ≫
        ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
          pfWhiskerLeft F'' psi) :=
    Bicategory.associator_inv_naturality_middle _ _ _
  have hDeltaOuter :
      (pfWhiskerRight eta2 G ◁ pfWhiskerRight phi G ◁
          (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi)) ≫
        (pfWhiskerRight eta2 G ◁
          (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta2)
            (pfWhiskerLeft F'' psi)).inv) =
      (pfWhiskerRight eta2 G ◁
          (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta1)
            (pfWhiskerLeft F'' psi)).inv) ≫
        (pfWhiskerRight eta2 G ◁
          ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
            pfWhiskerLeft F'' psi)) := by
    have h := congrArg (fun m => pfWhiskerRight eta2 G ◁ m) hDeltaInner
    simpa only [Bicategory.whiskerLeft_comp] using h
  have hGamma :
      (pfWhiskerRightMod G Gamma ▷
          (pfWhiskerRight phi G ≫
            (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi))) ≫
        (pfWhiskerRight eta2 G ◁
          (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta1)
            (pfWhiskerLeft F'' psi)).inv) =
      (pfWhiskerRight eta1 G ◁
          (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta1)
            (pfWhiskerLeft F'' psi)).inv) ≫
        (pfWhiskerRightMod G Gamma ▷
          ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
            pfWhiskerLeft F'' psi)) :=
    (Bicategory.whisker_exchange _ _).symm
  calc
    (pfWhiskerRightMod G Gamma ▷
          (pfWhiskerRight phi G ≫
            (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi))) ≫
        (pfWhiskerRight eta2 G ◁ pfWhiskerRight phi G ◁
          (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi)) ≫
        (pfWhiskerRight eta2 G ◁
          (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta2)
            (pfWhiskerLeft F'' psi)).inv)
      = (pfWhiskerRightMod G Gamma ▷
          (pfWhiskerRight phi G ≫
            (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi))) ≫
        (pfWhiskerRight eta2 G ◁
          (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta1)
            (pfWhiskerLeft F'' psi)).inv) ≫
        (pfWhiskerRight eta2 G ◁
          ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
            pfWhiskerLeft F'' psi)) := by
          rw [hDeltaOuter]
    _ = (pfWhiskerRight eta1 G ◁
          (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta1)
            (pfWhiskerLeft F'' psi)).inv) ≫
        (pfWhiskerRightMod G Gamma ▷
          ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
            pfWhiskerLeft F'' psi)) ≫
        (pfWhiskerRight eta2 G ◁
          ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
            pfWhiskerLeft F'' psi)) := by
          rw [← Category.assoc, hGamma, Category.assoc]

/-- Full-context lift of `compMapCompRest_F3_mixed_naturality_right`.

Its result has the same-index pair `F2₁ ≫ F3₁` contiguous under the
fixed Step1 factor; the existing pentagon can therefore fire in reverse on
the next step. The Gamma/Delta outputs after `F3` and the `F4`--`F7` suffix
remain explicit and unchanged. -/
private theorem compMapCompRest_F3_mixed_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRightMod G Gamma ▷
        (pfWhiskerRight phi G ≫
          (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi))) ≫
      (pfWhiskerRight eta2 G ◁ pfWhiskerRight phi G ◁
        (pfWhiskerLeftMod F'' Delta ▷ pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta2)
          (pfWhiskerLeft F'' psi)).inv) ≫
      (compMapCompRestAfterF3Right A B C eta2 theta2 phi psi).hom) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta1)
          (pfWhiskerLeft F'' psi)).inv) ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
          pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF3Right A B C eta2 theta2 phi psi).hom) := by
  have hMixed := compMapCompRest_F3_mixed_naturality_right A B C
    Gamma Delta phi psi
  have hTail := congrArg
    (· ≫ (compMapCompRestAfterF3Right A B C eta2 theta2 phi psi).hom) hMixed
  have hLifted := congrArg
    (fun m => (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
      pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)).hom ≫ m)) hTail
  simpa only [Category.assoc] using hLifted

/-- Reverse pentagon splice under the fixed Step1 factor.

The same-index `F2₁ ≫ F3₁` pair produced by
`compMapCompRest_F3_mixed_ctx_right` is the right-hand side of
`compMapCompRest_hPentRight_tail` at `(eta1, theta1)`. Reversing that equality
exposes its three-factor pentagon word. The tail is exactly Gamma-after-F3,
Delta-after-F3, and the unchanged `F4`--`F7` suffix at `(eta2, theta2)`. -/
private theorem compMapCompRest_hPentRight_reverse_ctx
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta1)
          (pfWhiskerLeft F'' psi)).inv) ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
          pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF3Right A B C eta2 theta2 phi psi).hom) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
          pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF3Right A B C eta2 theta2 phi psi).hom) := by
  have hPent := (compMapCompRest_hPentRight_tail A B C eta1 theta1 phi psi
    ((pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
          pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF3Right A B C eta2 theta2 phi psi).hom)).symm
  let P := (pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
    pfWhiskerLeft F'' (theta1 ≫ psi)
  let F2 := (α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
    (pfWhiskerLeft F'' theta1 ≫ pfWhiskerLeft F'' psi)).hom
  let F3 := pfWhiskerRight eta1 G ◁
    (α_ (pfWhiskerRight phi G) (pfWhiskerLeft F'' theta1)
      (pfWhiskerLeft F'' psi)).inv
  let H1 := (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
    (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv
  let H2 := (α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
    (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi
  let H3 := (α_ (pfWhiskerRight eta1 G)
    (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
    (pfWhiskerLeft F'' psi)).hom
  let R := pfWhiskerRightMod G Gamma ▷
    ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
      pfWhiskerLeft F'' psi)
  let D := pfWhiskerRight eta2 G ◁
    ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
      pfWhiskerLeft F'' psi)
  let T := (compMapCompRestAfterF3Right A B C eta2 theta2 phi psi).hom
  change (F2 ≫ F3 ≫ R ≫ D ≫ T) = (H1 ≫ H2 ≫ H3 ≫ R ≫ D ≫ T) at hPent
  have hLifted := congrArg (fun m => P ≫ m) hPent
  change P ≫ (F2 ≫ (F3 ≫ (R ≫ (D ≫ T)))) =
    P ≫ (H1 ≫ (H2 ≫ (H3 ≫ (R ≫ (D ≫ T)))))
  exact hLifted

/-- Expose `F4₂` under the reverse-pentagon context.

At this point Delta has already crossed `F3`, so the older component helper
`compMapCompRest_F4_level_bridge_right_app` (whose input contains the
pre-`F3` Delta/F3/F4 block) is not the syntactic boundary here. The exposed
factor instead matches transformation-level `interchanger_nat_right` after
right whiskering by `psi`. -/
private theorem compMapCompRest_F4_head_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
          pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF3Right A B C eta2 theta2 phi psi).hom) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((interchanger phi theta2).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF4Right A B C eta2 theta2 phi psi).hom) := by
  rw [compMapCompRestAfterF3_hom_head_split_right A B C eta2 theta2 phi psi]

/-- Mixed-index naturality of the shelled interchanger factor `F4`.

Delta crosses the interchanger by `interchanger_nat_right`, right-whiskered
by `psi` and lifted under `pfWhiskerRight eta2 G`. Gamma then crosses the
resulting `theta1`-indexed `F4` by `whisker_exchange`. -/
private theorem compMapCompRest_F4_mixed_naturality_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((interchanger phi theta2).hom ▷ pfWhiskerLeft F'' psi)) =
    (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G') ≫
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G') ▷
          pfWhiskerLeft F'' psi)) := by
  have hDeltaInner :
      ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
          pfWhiskerLeft F'' psi) ≫
        ((interchanger phi theta2).hom ▷ pfWhiskerLeft F'' psi) =
      ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi) ≫
        ((pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G') ▷
          pfWhiskerLeft F'' psi) := by
    have h := congrArg (fun m => m ▷ pfWhiskerLeft F'' psi)
      (interchanger_nat_right phi Delta)
    simpa only [Bicategory.comp_whiskerRight] using h
  have hDeltaOuter :
      (pfWhiskerRight eta2 G ◁
          ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
            pfWhiskerLeft F'' psi)) ≫
        (pfWhiskerRight eta2 G ◁
          ((interchanger phi theta2).hom ▷ pfWhiskerLeft F'' psi)) =
      (pfWhiskerRight eta2 G ◁
          ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
        (pfWhiskerRight eta2 G ◁
          ((pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G') ▷
            pfWhiskerLeft F'' psi)) := by
    have h := congrArg (fun m => pfWhiskerRight eta2 G ◁ m) hDeltaInner
    simpa only [Bicategory.whiskerLeft_comp] using h
  have hGamma :
      (pfWhiskerRightMod G Gamma ▷
          ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
            pfWhiskerLeft F'' psi)) ≫
        (pfWhiskerRight eta2 G ◁
          ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) =
      (pfWhiskerRight eta1 G ◁
          ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
        (pfWhiskerRightMod G Gamma ▷
          ((pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G') ≫
            pfWhiskerLeft F'' psi)) :=
    (Bicategory.whisker_exchange _ _).symm
  calc
    (pfWhiskerRightMod G Gamma ▷
          ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
            pfWhiskerLeft F'' psi)) ≫
        (pfWhiskerRight eta2 G ◁
          ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
            pfWhiskerLeft F'' psi)) ≫
        (pfWhiskerRight eta2 G ◁
          ((interchanger phi theta2).hom ▷ pfWhiskerLeft F'' psi))
      = (pfWhiskerRightMod G Gamma ▷
          ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
            pfWhiskerLeft F'' psi)) ≫
        (pfWhiskerRight eta2 G ◁
          ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
        (pfWhiskerRight eta2 G ◁
          ((pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G') ▷
            pfWhiskerLeft F'' psi)) := by
          rw [hDeltaOuter]
    _ = (pfWhiskerRight eta1 G ◁
          ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
        (pfWhiskerRightMod G Gamma ▷
          ((pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G') ≫
            pfWhiskerLeft F'' psi)) ≫
        (pfWhiskerRight eta2 G ◁
          ((pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G') ▷
            pfWhiskerLeft F'' psi)) := by
          rw [← Category.assoc, hGamma, Category.assoc]

/-- Full-context lift of `compMapCompRest_F4_mixed_naturality_right`.

The result exposes `F4₁` followed by Gamma/Delta outputs and the folded
`F5`--`F7₂` suffix, which is the entry point for the existing `F5` runs. -/
private theorem compMapCompRest_F4_mixed_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1) ≫
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((pfWhiskerRight phi G ◁ pfWhiskerLeftMod F'' Delta) ▷
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((interchanger phi theta2).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF4Right A B C eta2 theta2 phi psi).hom) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G') ≫
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G') ▷
          pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF4Right A B C eta2 theta2 phi psi).hom) := by
  have hMixed := compMapCompRest_F4_mixed_naturality_right A B C
    Gamma Delta phi psi
  have hTail := congrArg
    (· ≫ (compMapCompRestAfterF4Right A B C eta2 theta2 phi psi).hom) hMixed
  have hLifted := congrArg
    (fun m => (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
      pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫ m)) hTail
  simpa only [Category.assoc] using hLifted

/-- Right `Rest₂` `F5₂` Gamma associator run: moves `Γ` past `F5₂` via inverse-left orientation,
with the
`Δ`-side held at `θ₁`.

`F5₂.hom = (α_ X₂ (L'₁ ≫ Y') l).inv` through `Iso.symm_hom`, where
`X₂ := pfWhiskerRight η₂ G`, `L'₁ := pfWhiskerLeft F' θ₁`,
`Y' := pfWhiskerRight φ G'`, `l := pfWhiskerLeft F'' ψ` (fourth factor
of `compMapCompRest`). The middle argument is the composite
`L'₁ ≫ Y'`, and the `.inv` target is `(X₁ ≫ (L'₁ ≫ Y')) ≫ l`.
The corresponding tail is `modΓ ▷ (L'₁ ≫ Y') ▷ l`,
i.e. `(modΓ ▷ (L'₁ ≫ Y')) ▷ l`, which
is exactly `Bicategory.associator_inv_naturality_left` at
`η := modΓ`, `g := L'₁ ≫ Y'`, `h := l`.

Endpoints: `{η₁ η₂ : F ⟶ F'}`, `{θ₁ : G ⟶ G'}`,
`(Γ : η₁ ⟶ η₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the
unprimed `Hom B C` base. All `≫`-chains right-nested; `◁`/`▷`
precedence as in the left helper. Closed by single-fire
`Bicategory.associator_inv_naturality_left`. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF5GammaInvLeftRight {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {η₁ η₂ : F ⟶ F'} {θ₁ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    pfWhiskerRightMod G Γ ▷
        ((pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G') ≫
          pfWhiskerLeft F'' ψ) ≫
      (α_ (pfWhiskerRight η₂ G)
        (pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G')
        (pfWhiskerLeft F'' ψ)).inv =
    (α_ (pfWhiskerRight η₁ G)
      (pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G')
      (pfWhiskerLeft F'' ψ)).inv ≫
      pfWhiskerRightMod G Γ ▷ (pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G') ▷
        pfWhiskerLeft F'' ψ :=
  Bicategory.associator_inv_naturality_left _ _ _

/-- Tail-parametric lift of the right `Rest₂` `F5₂` Gamma associator run: the bare
`compMapCompRest_hF5GammaInvLeftRight`
equation postcomposed with the remaining `Rest` tail.

The occurrence is right-associated (`P ≫ F5 ≫ tail`), so the closed bare
run is not a syntactic subterm; postcomposing it with `tail` and
reassociating closes the goal. The first factor
(`modΓ ▷ ((L'₁ ≫ Y') ≫ l)` with `modΓ := pfWhiskerRightMod G Γ`,
`L'₁ := pfWhiskerLeft F' θ₁`, `Y' := pfWhiskerRight φ G'`,
`l := pfWhiskerLeft F'' ψ`) is verbatim the bare run's, over the
composite middle `L'₁ ≫ Y'` (the lift retains the same bare factors).

Endpoints: `{η₁ η₂ : F ⟶ F'}`, `{θ₁ : G ⟶ G'}`,
`(Γ : η₁ ⟶ η₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the
unprimed `Hom B C` base. `{X} (tail : … ⟶ X)` parameterizes the exact
remaining `Rest` tail (post-`F5` remainder, instantiated at assembly)
with a fully typed 1-cell target: the bare-RHS target, which carries
`η₂` since `Γ` has moved past `F5` (at held `θ₁`, unlike the `F2`
right-nested target). All `≫`-chains right-nested
(`Category.assoc` orientation); `◁` is right-associative, `▷`
left-associative, as in the bare run. Closed by single-fire
`congrArg (· ≫ tail)` over the bare run plus narrow
`simpa only [Category.assoc]` reassociation only. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF5GammaInvLeftRight_tail {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {η₁ η₂ : F ⟶ F'} {θ₁ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'')
    {X} (tail : ((pfWhiskerRight η₂ G ≫ (pfWhiskerLeft F' θ₁ ≫
      pfWhiskerRight φ G')) ≫ pfWhiskerLeft F'' ψ) ⟶ X) :
    ((pfWhiskerRightMod G Γ ▷ ((pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G') ≫
      pfWhiskerLeft F'' ψ)) ≫
      (α_ (pfWhiskerRight η₂ G)
        (pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G')
        (pfWhiskerLeft F'' ψ)).inv ≫
      tail) =
    ((α_ (pfWhiskerRight η₁ G)
      (pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G')
      (pfWhiskerLeft F'' ψ)).inv ≫
      pfWhiskerRightMod G Γ ▷ (pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G') ▷
        pfWhiskerLeft F'' ψ ≫
      tail) := by
  have h := congrArg (· ≫ tail)
    (compMapCompRest_hF5GammaInvLeftRight A B C Γ φ ψ)
  simpa only [Category.assoc] using h

/-- Right `Rest₂` `F5₂` Delta associator run: moves `Δ` past `F5₂`
via inverse-middle orientation, with the `Γ`-side held at `η₂`.

The unparenthesized LHS `X₂ ◁ (modΔ ▷ Y') ▷ l` parses as
`X₂ ◁ ((modΔ ▷ Y') ▷ l)` under the Mathlib convention (`◁` `infixr:81`,
`▷` `infixl:81`, exactly as in
`Bicategory.associator_inv_naturality_middle`'s own LHS `f ◁ η ▷ h`),
while the RHS `(X₂ ◁ (modΔ ▷ Y')) ▷ l` matches that lemma's RHS
`(f ◁ η) ▷ h`, at `η := modΔ ▷ Y'`, `h := l`.

Endpoints: `{θ₁ θ₂ : G ⟶ G'}`, `(η₂ : F ⟶ F')`,
`(Δ : θ₁ ⟶ θ₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the
unprimed `Hom B C` base. All `≫`-chains right-nested (`Category.assoc`
orientation); `◁` is right-associative, `▷` left-associative, as in
the left helper. Closed by single-fire
`Bicategory.associator_inv_naturality_middle`. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF5DeltaInvMiddleRight {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {θ₁ θ₂ : G ⟶ G'}
    (η₂ : F ⟶ F') (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    pfWhiskerRight η₂ G ◁
        (pfWhiskerLeftMod F' Δ ▷ pfWhiskerRight φ G') ▷
        pfWhiskerLeft F'' ψ ≫
      (α_ (pfWhiskerRight η₂ G)
        (pfWhiskerLeft F' θ₂ ≫ pfWhiskerRight φ G')
        (pfWhiskerLeft F'' ψ)).inv =
    (α_ (pfWhiskerRight η₂ G)
      (pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G')
      (pfWhiskerLeft F'' ψ)).inv ≫
      (pfWhiskerRight η₂ G ◁
        (pfWhiskerLeftMod F' Δ ▷ pfWhiskerRight φ G')) ▷
        pfWhiskerLeft F'' ψ :=
  Bicategory.associator_inv_naturality_middle _ _ _

/-- Tail-parametric lift of the right `Rest₂` `F5₂` Delta associator run: the bare
`compMapCompRest_hF5DeltaInvMiddleRight`
equation postcomposed with the remaining `Rest` tail.

The occurrence is right-associated (`P ≫ F5 ≫ tail`), so the closed bare
run is not a syntactic subterm; postcomposing it with `tail` and
reassociating closes the goal. The first factor
(`X₂ ◁ (modΔ ▷ Y') ▷ l` with `X₂ := pfWhiskerRight η₂ G`,
`modΔ := pfWhiskerLeftMod F' Δ`, `Y' := pfWhiskerRight φ G'`,
`l := pfWhiskerLeft F'' ψ`) is verbatim the bare run's, over the
composite middle `L'₁ ≫ Y'` / `L'₂ ≫ Y'` (the lift reuses the bare factors unchanged).

Endpoints: `{θ₁ θ₂ : G ⟶ G'}`, `(η₂ : F ⟶ F')`,
`(Δ : θ₁ ⟶ θ₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the
unprimed `Hom B C` base. `{X} (tail : … ⟶ X)` parameterizes the exact
remaining `Rest` tail (post-`F5` remainder, instantiated at assembly)
with a fully typed 1-cell target: the bare-RHS target, which carries
`θ₂` since `Δ` has moved past `F5` (at held `η₂`, unlike the `F5`
Gamma `θ₁` tail). All `≫`-chains right-nested
(`Category.assoc` orientation); `◁` is right-associative, `▷`
left-associative, as in the bare run. Closed by single-fire
`congrArg (· ≫ tail)` over the bare run plus narrow
`simpa only [Category.assoc]` reassociation only. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF5DeltaInvMiddleRight_tail {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {θ₁ θ₂ : G ⟶ G'}
    (η₂ : F ⟶ F') (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'')
    {X} (tail : ((pfWhiskerRight η₂ G ≫ (pfWhiskerLeft F' θ₂ ≫
      pfWhiskerRight φ G')) ≫ pfWhiskerLeft F'' ψ) ⟶ X) :
    ((pfWhiskerRight η₂ G ◁
        (pfWhiskerLeftMod F' Δ ▷ pfWhiskerRight φ G') ▷
        pfWhiskerLeft F'' ψ) ≫
      (α_ (pfWhiskerRight η₂ G)
        (pfWhiskerLeft F' θ₂ ≫ pfWhiskerRight φ G')
        (pfWhiskerLeft F'' ψ)).inv ≫
      tail) =
    ((α_ (pfWhiskerRight η₂ G)
      (pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G')
      (pfWhiskerLeft F'' ψ)).inv ≫
      (pfWhiskerRight η₂ G ◁
        (pfWhiskerLeftMod F' Δ ▷ pfWhiskerRight φ G')) ▷
        pfWhiskerLeft F'' ψ ≫
      tail) := by
  have h := congrArg (· ≫ tail)
    (compMapCompRest_hF5DeltaInvMiddleRight A B C η₂ Δ φ ψ)
  simpa only [Category.assoc] using h

/-- Right `Rest₂` `F6₂` Gamma inner associator run:
moves `Γ` past the inner `F6₂` triple via inverse-left orientation, with
the `Δ`-side held at `θ₁`.

Unlike `F5₂` (composite middle `L'₁ ≫ Y'`), the `F6₂` inner middle
argument is the simple 1-cell `L'₁ := pfWhiskerLeft F' θ₁` with
`Y' := pfWhiskerRight φ G'`, so the tail
`modΓ ▷ L'₁ ▷ Y'` is well-typed here: this is exactly
`Bicategory.associator_inv_naturality_left` at `η := pfWhiskerRightMod G Γ`,
`g := L'₁`, `h := Y'`.

Endpoints: `{η₁ η₂ : F ⟶ F'}`, `{θ₁ : G ⟶ G'}`,
`(Γ : η₁ ⟶ η₂)`, `(φ : F' ⟶ F'')`; `G` is the unprimed `Hom B C`
base (`ψ` is not taken: the fixed `▷ l` shell with
`l := pfWhiskerLeft F'' ψ` lives in the lift
`compMapCompRest_hF6GammaInvLeftRight` below). All `≫`-chains
right-nested; `◁`/`▷` precedence as in the left helper. Closed by
single-fire `Bicategory.associator_inv_naturality_left`. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF6GammaInvLeftInnerRight {F F' F'' : Hom A B}
    {G G' : Hom B C} {η₁ η₂ : F ⟶ F'} {θ₁ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (φ : F' ⟶ F'') :
    pfWhiskerRightMod G Γ ▷
        (pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G') ≫
      (α_ (pfWhiskerRight η₂ G)
        (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv =
    (α_ (pfWhiskerRight η₁ G)
      (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ≫
      pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁ ▷
        pfWhiskerRight φ G' :=
  Bicategory.associator_inv_naturality_left _ _ _

/-- Tail-parametric lift of the right `Rest₂` `F6₂` Gamma inner associator run: the bare
`compMapCompRest_hF6GammaInvLeftInnerRight`
equation postcomposed with the remaining tail.

The occurrence is right-associated (`P ≫ F6 ≫ tail`), so the closed bare
run is not a syntactic subterm; postcomposing it with `tail` and
reassociating closes the goal. The first factor
(`modΓ ▷ (L'₁ ≫ Y')` with `modΓ := pfWhiskerRightMod G Γ`,
`L'₁ := pfWhiskerLeft F' θ₁`, `Y' := pfWhiskerRight φ G'`) is verbatim the
bare run's, over the simple inner middle `L'₁`; the RHS nested split tail
`modΓ ▷ L'₁ ▷ Y'` is verbatim the bare run's and well-typed here (the inner middle is a single
1-cell).

Endpoints: `{η₁ η₂ : F ⟶ F'}`, `{θ₁ : G ⟶ G'}`,
`(Γ : η₁ ⟶ η₂)`, `(φ : F' ⟶ F'')`; `G` is the unprimed `Hom B C` base
(no `ψ`: the fixed `▷ l` shell lives in the
`compMapCompRest_hF6GammaInvLeftRight` lift below). `{X} (tail : … ⟶ X)`
parameterizes the exact remaining tail with a fully typed 1-cell target:
the bare-RHS target, which carries `η₂` since `Γ` has moved past the inner
`F6` triple (at held `θ₁`, unlike the `F5` composite-middle target). All
`≫`-chains right-nested (`Category.assoc` orientation); `◁` is
right-associative, `▷` left-associative, as in the bare run. Closed by
single-fire `congrArg (· ≫ tail)` over the bare run plus narrow
`simpa only [Category.assoc]` reassociation only. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF6GammaInvLeftInnerRight_tail {F F' F'' : Hom A B}
    {G G' : Hom B C} {η₁ η₂ : F ⟶ F'} {θ₁ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (φ : F' ⟶ F'')
    {X} (tail : ((pfWhiskerRight η₂ G ≫ pfWhiskerLeft F' θ₁) ≫
      pfWhiskerRight φ G') ⟶ X) :
    ((pfWhiskerRightMod G Γ ▷ (pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G')) ≫
      (α_ (pfWhiskerRight η₂ G)
        (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ≫
      tail) =
    ((α_ (pfWhiskerRight η₁ G)
      (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ≫
      pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁ ▷
        pfWhiskerRight φ G' ≫
      tail) := by
  have h := congrArg (· ≫ tail)
    (compMapCompRest_hF6GammaInvLeftInnerRight A B C Γ φ)
  simpa only [Category.assoc] using h

/-- Right `Rest₂` `F6₂` Delta inner associator run: moves `Δ` past the inner `F6₂` triple via
inverse-middle
orientation, with the `Γ`-side held at `η₂`.

This is exactly `Bicategory.associator_inv_naturality_middle` at
`f := pfWhiskerRight η₂ G`, `η := pfWhiskerLeftMod F' Δ`,
`h := pfWhiskerRight φ G'`: the written LHS
`X₂ ◁ (modΔ ▷ Y')` is the lemma's own `f ◁ η ▷ h` parse
(`◁` `infixr:81` / `▷` `infixl:81`, as recorded for the `F5` run),
and the written RHS `(X₂ ◁ modΔ) ▷ Y'` is the lemma's `(f ◁ η) ▷ h`;
the explicit parentheses fix both parses regardless.

Endpoints: `{θ₁ θ₂ : G ⟶ G'}`, `(η₂ : F ⟶ F')`,
`(Δ : θ₁ ⟶ θ₂)`, `(φ : F' ⟶ F'')`; `G` is the unprimed `Hom B C`
base (`ψ` is not taken: the fixed `▷ l` shell with
`l := pfWhiskerLeft F'' ψ` lives in the lift
`compMapCompRest_hF6DeltaInvMiddleRight` below). All `≫`-chains
right-nested; `◁` is right-associative, `▷` left-associative, as in
the left helper. Closed by single-fire
`Bicategory.associator_inv_naturality_middle`. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF6DeltaInvMiddleInnerRight {F F' F'' : Hom A B}
    {G G' : Hom B C} {θ₁ θ₂ : G ⟶ G'}
    (η₂ : F ⟶ F') (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') :
    pfWhiskerRight η₂ G ◁
        (pfWhiskerLeftMod F' Δ ▷ pfWhiskerRight φ G') ≫
      (α_ (pfWhiskerRight η₂ G)
        (pfWhiskerLeft F' θ₂) (pfWhiskerRight φ G')).inv =
    (α_ (pfWhiskerRight η₂ G)
      (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ≫
      (pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ) ▷
        pfWhiskerRight φ G' :=
  Bicategory.associator_inv_naturality_middle _ _ _

/-- Tail-parametric lift of the right `Rest₂` `F6₂` Delta inner associator run: the bare
`compMapCompRest_hF6DeltaInvMiddleInnerRight`
equation postcomposed with the remaining tail.

The occurrence is right-associated (`P ≫ F6 ≫ tail`), so the closed bare
run is not a syntactic subterm; postcomposing it with `tail` and
reassociating closes the goal. The first factor
(`X₂ ◁ (modΔ ▷ Y')` with `X₂ := pfWhiskerRight η₂ G`,
`modΔ := pfWhiskerLeftMod F' Δ`, `Y' := pfWhiskerRight φ G'`) is verbatim
the bare run's, over the simple inner triple; the RHS nested split tail
`(X₂ ◁ modΔ) ▷ Y'` is verbatim the bare run's with explicit parentheses
fixing both parses (the inner middle is a single 1-cell).

Endpoints: `{θ₁ θ₂ : G ⟶ G'}`, `(η₂ : F ⟶ F')`,
`(Δ : θ₁ ⟶ θ₂)`, `(φ : F' ⟶ F'')`; `G` is the unprimed `Hom B C` base
(no `ψ`: the fixed `▷ l` shell lives in the
`compMapCompRest_hF6DeltaInvMiddleRight` lift below). `{X} (tail : … ⟶ X)`
parameterizes the exact remaining tail with a fully typed 1-cell target:
the bare-RHS target, which carries `θ₂` since `Δ` has moved past the inner
`F6` triple (at held `η₂`, unlike the `F6` Gamma inner `η₂`-at-`θ₁`
target). All `≫`-chains right-nested (`Category.assoc` orientation);
`◁` is right-associative, `▷` left-associative, as in the bare run.
Closed by single-fire `congrArg (· ≫ tail)` over the bare run plus narrow
`simpa only [Category.assoc]` reassociation only. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF6DeltaInvMiddleInnerRight_tail {F F' F'' : Hom A B}
    {G G' : Hom B C} {θ₁ θ₂ : G ⟶ G'}
    (η₂ : F ⟶ F') (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'')
    {X} (tail : ((pfWhiskerRight η₂ G ≫ pfWhiskerLeft F' θ₂) ≫
      pfWhiskerRight φ G') ⟶ X) :
    ((pfWhiskerRight η₂ G ◁
        (pfWhiskerLeftMod F' Δ ▷ pfWhiskerRight φ G')) ≫
      (α_ (pfWhiskerRight η₂ G)
        (pfWhiskerLeft F' θ₂) (pfWhiskerRight φ G')).inv ≫
      tail) =
    ((α_ (pfWhiskerRight η₂ G)
      (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ≫
      (pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ) ▷
        pfWhiskerRight φ G' ≫
      tail) := by
  have h := congrArg (· ≫ tail)
    (compMapCompRest_hF6DeltaInvMiddleInnerRight A B C η₂ Δ φ)
  simpa only [Category.assoc] using h

/-- Right `Rest₂` `F6₂` Gamma run under the fixed right-whisker shell:
the distributed `▷ l` lift of
`compMapCompRest_hF6GammaInvLeftInnerRight` with
`l := pfWhiskerLeft F'' ψ` fixed.

`F6₂.hom` (fifth `compMapCompRest` factor,
`(whiskerRightIso (α_ X₂ L'₂ Y') l).symm`) enters the plain `◁`/`▷`
alphabet as `(α_ X₂ L'₂ Y').inv ▷ l` through `Iso.symm_hom` then
`Bicategory.whiskerRightIso_inv` (both lemmas account for the `.symm.hom` projection,
once per `Rest₁`/`Rest₂` occurrence). This
states the resulting distributed occurrence equation, proved by the
`← comp_whiskerRight` fold / inner run / `comp_whiskerRight` unfold
triple mirroring the left `hGammaRight` calc (a bare
`congrArg (· ▷ l)` would leave the folded form, which is not the
assembly occurrence shape).

Endpoints: `{η₁ η₂ : F ⟶ F'}`, `{θ₁ : G ⟶ G'}`,
`(Γ : η₁ ⟶ η₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the
unprimed `Hom B C` base. All `≫`-chains right-nested (`Category.assoc`
orientation); `◁`/`▷` precedence as in the left helper. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF6GammaInvLeftRight {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {η₁ η₂ : F ⟶ F'} {θ₁ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    (((pfWhiskerRightMod G Γ ▷
        (pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G')) ▷
        pfWhiskerLeft F'' ψ) ≫
      ((α_ (pfWhiskerRight η₂ G)
        (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ▷
        pfWhiskerLeft F'' ψ)) =
    (((α_ (pfWhiskerRight η₁ G)
        (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ▷
        pfWhiskerLeft F'' ψ) ≫
      ((pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁ ▷
        pfWhiskerRight φ G') ▷
        pfWhiskerLeft F'' ψ)) := by
  calc (((pfWhiskerRightMod G Γ ▷
            (pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G')) ▷
            pfWhiskerLeft F'' ψ) ≫
          ((α_ (pfWhiskerRight η₂ G)
            (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ▷
            pfWhiskerLeft F'' ψ))
      = (((pfWhiskerRightMod G Γ ▷
            (pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G')) ≫
          (α_ (pfWhiskerRight η₂ G)
            (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv) ▷
          pfWhiskerLeft F'' ψ) := by
        rw [← Bicategory.comp_whiskerRight]
    _ = (((α_ (pfWhiskerRight η₁ G)
            (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ≫
          pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁ ▷
            pfWhiskerRight φ G') ▷
          pfWhiskerLeft F'' ψ) := by
        rw [compMapCompRest_hF6GammaInvLeftInnerRight A B C Γ φ]
    _ = ((((α_ (pfWhiskerRight η₁ G)
            (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ▷
            pfWhiskerLeft F'' ψ) ≫
          ((pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁ ▷
            pfWhiskerRight φ G') ▷
            pfWhiskerLeft F'' ψ))) := by
        rw [Bicategory.comp_whiskerRight]

/-- Tail-parametric lift of the right `Rest₂` `F6₂` Gamma shelled run: the distributed `▷ l`
equation
`compMapCompRest_hF6GammaInvLeftRight` postcomposed with the remaining tail.

The occurrence is right-associated (`P ≫ F6 ≫ tail`), so the closed shelled
run is not a syntactic subterm; postcomposing it with `tail` and
reassociating closes the goal. All four factors carry the distributed
`▷ l` shell (`l := pfWhiskerLeft F'' ψ`) verbatim from the shelled run:
the LHS leading pair (`(modΓ ▷ (L'₁ ≫ Y')) ▷ l` with
`modΓ := pfWhiskerRightMod G Γ`, `L'₁ := pfWhiskerLeft F' θ₁`,
`Y' := pfWhiskerRight φ G'`) and the RHS nested split tail
(`(modΓ ▷ L'₁ ▷ Y') ▷ l`) are verbatim the shelled run's (unlike the
folded `≫`-then-`▷ l` form, which is not the assembly occurrence shape,
per the shelled run).

Endpoints: `{η₁ η₂ : F ⟶ F'}`, `{θ₁ : G ⟶ G'}`,
`(Γ : η₁ ⟶ η₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the unprimed
`Hom B C` base. `{X} (tail : … ⟶ X)` parameterizes the exact remaining tail
with a fully typed 1-cell target: the shelled-RHS target, which carries
`η₂` since `Γ` has moved past the shelled `F6` triple (at held `θ₁`,
unlike the `F5` composite-middle tail, and with the `▷ l` shell, unlike
the inner tail). All `≫`-chains right-nested (`Category.assoc`
orientation); `◁` is right-associative, `▷` left-associative, as in the
shelled run. Closed by single-fire `congrArg (· ≫ tail)` over the shelled
run plus narrow `simpa only [Category.assoc]` reassociation only.
This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF6GammaInvLeftRight_tail {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {η₁ η₂ : F ⟶ F'} {θ₁ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'')
    {X} (tail : (((pfWhiskerRight η₂ G ≫ pfWhiskerLeft F' θ₁) ≫
      pfWhiskerRight φ G') ≫ pfWhiskerLeft F'' ψ) ⟶ X) :
    (((pfWhiskerRightMod G Γ ▷
        (pfWhiskerLeft F' θ₁ ≫ pfWhiskerRight φ G')) ▷
        pfWhiskerLeft F'' ψ) ≫
      ((α_ (pfWhiskerRight η₂ G)
        (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ▷
        pfWhiskerLeft F'' ψ) ≫
      tail) =
    (((α_ (pfWhiskerRight η₁ G)
        (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ▷
        pfWhiskerLeft F'' ψ) ≫
      ((pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁ ▷
        pfWhiskerRight φ G') ▷
        pfWhiskerLeft F'' ψ) ≫
      tail) := by
  have h := congrArg (· ≫ tail)
    (compMapCompRest_hF6GammaInvLeftRight A B C Γ φ ψ)
  simpa only [Category.assoc] using h

/-- Right `Rest₂` `F6₂` Delta run under the fixed right-whisker shell:
the distributed `▷ l` lift of
`compMapCompRest_hF6DeltaInvMiddleInnerRight` with
`l := pfWhiskerLeft F'' ψ` fixed.

Normalization and lift discipline are as in
`compMapCompRest_hF6GammaInvLeftRight`: `Iso.symm_hom` then
`Bicategory.whiskerRightIso_inv` exposes the `(α_ …).inv ▷ l`
occurrence, and the `← comp_whiskerRight` fold / inner run /
`comp_whiskerRight` unfold triple (mirroring the left
`hGammaRight` calc) states the distributed occurrence equation.

Endpoints: `{θ₁ θ₂ : G ⟶ G'}`, `(η₂ : F ⟶ F')`,
`(Δ : θ₁ ⟶ θ₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the
unprimed `Hom B C` base. All `≫`-chains right-nested (`Category.assoc`
orientation); `◁` is right-associative, `▷` left-associative, as in
the left helper.
This is not the full private `compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF6DeltaInvMiddleRight {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {θ₁ θ₂ : G ⟶ G'}
    (η₂ : F ⟶ F') (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    ((((pfWhiskerRight η₂ G ◁
        (pfWhiskerLeftMod F' Δ ▷ pfWhiskerRight φ G')) ▷
        pfWhiskerLeft F'' ψ) ≫
      ((α_ (pfWhiskerRight η₂ G)
        (pfWhiskerLeft F' θ₂) (pfWhiskerRight φ G')).inv ▷
        pfWhiskerLeft F'' ψ))) =
    ((((α_ (pfWhiskerRight η₂ G)
        (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ▷
        pfWhiskerLeft F'' ψ) ≫
      (((pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ) ▷
        pfWhiskerRight φ G') ▷
        pfWhiskerLeft F'' ψ))) := by
  calc ((((pfWhiskerRight η₂ G ◁
            (pfWhiskerLeftMod F' Δ ▷ pfWhiskerRight φ G')) ▷
            pfWhiskerLeft F'' ψ) ≫
          ((α_ (pfWhiskerRight η₂ G)
            (pfWhiskerLeft F' θ₂) (pfWhiskerRight φ G')).inv ▷
            pfWhiskerLeft F'' ψ)))
      = ((((pfWhiskerRight η₂ G ◁
            (pfWhiskerLeftMod F' Δ ▷ pfWhiskerRight φ G')) ≫
          (α_ (pfWhiskerRight η₂ G)
            (pfWhiskerLeft F' θ₂) (pfWhiskerRight φ G')).inv) ▷
          pfWhiskerLeft F'' ψ)) := by
        rw [← Bicategory.comp_whiskerRight]
    _ = ((((α_ (pfWhiskerRight η₂ G)
            (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ≫
          (pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ) ▷
            pfWhiskerRight φ G') ▷
          pfWhiskerLeft F'' ψ)) := by
        rw [compMapCompRest_hF6DeltaInvMiddleInnerRight A B C η₂ Δ φ]
    _ = (((((α_ (pfWhiskerRight η₂ G)
            (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ▷
            pfWhiskerLeft F'' ψ) ≫
          (((pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ) ▷
            pfWhiskerRight φ G') ▷
            pfWhiskerLeft F'' ψ)))) := by
        rw [Bicategory.comp_whiskerRight]

/-- Tail-parametric lift of the right `Rest₂` `F6₂` Delta shelled run: the distributed `▷ l`
equation
`compMapCompRest_hF6DeltaInvMiddleRight` postcomposed with the remaining tail.

The occurrence is right-associated (`P ≫ F6 ≫ tail`), so the closed shelled
run is not a syntactic subterm; postcomposing it with `tail` and
reassociating closes the goal. All four factors carry the distributed
`▷ l` shell (`l := pfWhiskerLeft F'' ψ`) verbatim from the shelled run:
the LHS leading pair (`(X₂ ◁ (modΔ ▷ Y')) ▷ l` with
`X₂ := pfWhiskerRight η₂ G`, `modΔ := pfWhiskerLeftMod F' Δ`,
`Y' := pfWhiskerRight φ G'`) and the RHS nested split tail
(`((X₂ ◁ modΔ) ▷ Y') ▷ l`) are verbatim the shelled run's (unlike the
folded `≫`-then-`▷ l` form, which is not the assembly occurrence shape,
per the shelled run).

Endpoints: `{θ₁ θ₂ : G ⟶ G'}`, `(η₂ : F ⟶ F')`,
`(Δ : θ₁ ⟶ θ₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the unprimed
`Hom B C` base. `{X} (tail : … ⟶ X)` parameterizes the exact remaining tail
with a fully typed 1-cell target: the shelled-RHS target, which carries
`θ₂` since `Δ` has moved past the shelled `F6` triple (at held `η₂`,
unlike the `F5` composite-middle tail, and with the `▷ l` shell, unlike
the inner tail, and unlike the `F6` Gamma shelled `η₂`-at-`θ₁` tail).
All `≫`-chains right-nested (`Category.assoc`
orientation); `◁` is right-associative, `▷` left-associative, as in the
shelled run. Closed by single-fire `congrArg (· ≫ tail)` over the shelled
run plus narrow `simpa only [Category.assoc]` reassociation only.
This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF6DeltaInvMiddleRight_tail {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {θ₁ θ₂ : G ⟶ G'}
    (η₂ : F ⟶ F') (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'')
    {X} (tail : (((pfWhiskerRight η₂ G ≫ pfWhiskerLeft F' θ₂) ≫
      pfWhiskerRight φ G') ≫ pfWhiskerLeft F'' ψ) ⟶ X) :
    (((pfWhiskerRight η₂ G ◁
        (pfWhiskerLeftMod F' Δ ▷ pfWhiskerRight φ G')) ▷
        pfWhiskerLeft F'' ψ) ≫
      ((α_ (pfWhiskerRight η₂ G)
        (pfWhiskerLeft F' θ₂) (pfWhiskerRight φ G')).inv ▷
        pfWhiskerLeft F'' ψ) ≫
      tail) =
    (((α_ (pfWhiskerRight η₂ G)
        (pfWhiskerLeft F' θ₁) (pfWhiskerRight φ G')).inv ▷
        pfWhiskerLeft F'' ψ) ≫
      (((pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ) ▷
        pfWhiskerRight φ G') ▷
        pfWhiskerLeft F'' ψ) ≫
      tail) := by
  have h := congrArg (· ≫ tail)
    (compMapCompRest_hF6DeltaInvMiddleRight A B C η₂ Δ φ ψ)
  simpa only [Category.assoc] using h

/-- Expose `F5₂` under the transported `F4` context. -/
private theorem compMapCompRest_F5_head_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G') ≫
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G') ▷
          pfWhiskerLeft F'' psi)) ≫
      (compMapCompRestAfterF4Right A B C eta2 theta2 phi psi).hom) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G') ≫
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G') ▷
          pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta2 G)
        (pfWhiskerLeft F' theta2 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      (compMapCompRestAfterF5Right A B C eta2 theta2 phi psi).hom) := by
  rw [compMapCompRestAfterF4_hom_head_split_right A B C eta2 theta2 phi psi]

/-- Move Delta through `F5` first, retaining the fixed prefix and Gamma
output. The result exposes the `theta1`-indexed `F5` needed by the Gamma
run. -/
private theorem compMapCompRest_F5_Delta_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G') ≫
          pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRight eta2 G ◁
        ((pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G') ▷
          pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta2 G)
        (pfWhiskerLeft F' theta2 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      (compMapCompRestAfterF5Right A B C eta2 theta2 phi psi).hom) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G') ≫
          pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta2 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((pfWhiskerRight eta2 G ◁
        (pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G')) ▷
          pfWhiskerLeft F'' psi) ≫
      (compMapCompRestAfterF5Right A B C eta2 theta2 phi psi).hom) := by
  have hDelta := compMapCompRest_hF5DeltaInvMiddleRight_tail A B C
    eta2 Delta phi psi (compMapCompRestAfterF5Right A B C eta2 theta2 phi psi).hom
  have hLifted := congrArg
    (fun m => (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
      pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G') ≫
          pfWhiskerLeft F'' psi)) ≫ m)) hDelta
  simpa only [Category.assoc] using hLifted

/-- Move Gamma through the `theta1`-indexed `F5` after Delta. The output has
same-index `F5₁` followed by Gamma/Delta factors and the folded `F6`--`F7₂`
suffix. -/
private theorem compMapCompRest_F5_Gamma_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (pfWhiskerRightMod G Gamma ▷
        ((pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G') ≫
          pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta2 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((pfWhiskerRight eta2 G ◁
        (pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G')) ▷
          pfWhiskerLeft F'' psi) ≫
      (compMapCompRestAfterF5Right A B C eta2 theta2 phi psi).hom) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((pfWhiskerRightMod G Gamma ▷
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')) ▷
          pfWhiskerLeft F'' psi) ≫
      ((pfWhiskerRight eta2 G ◁
        (pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G')) ▷
          pfWhiskerLeft F'' psi) ≫
      (compMapCompRestAfterF5Right A B C eta2 theta2 phi psi).hom) := by
  have hGamma := compMapCompRest_hF5GammaInvLeftRight_tail A B C Gamma phi psi
    (((pfWhiskerRight eta2 G ◁
      (pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G')) ▷
        pfWhiskerLeft F'' psi) ≫
      (compMapCompRestAfterF5Right A B C eta2 theta2 phi psi).hom)
  have hLifted := congrArg
    (fun m => (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
      pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫ m)) hGamma
  simpa only [Category.assoc] using hLifted

/-- Expose shelled `F6₂` under the transported `F5` context. -/
private theorem compMapCompRest_F6_head_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((pfWhiskerRightMod G Gamma ▷
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')) ▷
          pfWhiskerLeft F'' psi) ≫
      ((pfWhiskerRight eta2 G ◁
        (pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G')) ▷
          pfWhiskerLeft F'' psi) ≫
      (compMapCompRestAfterF5Right A B C eta2 theta2 phi psi).hom) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((pfWhiskerRightMod G Gamma ▷
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')) ▷
          pfWhiskerLeft F'' psi) ≫
      ((pfWhiskerRight eta2 G ◁
        (pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G')) ▷
          pfWhiskerLeft F'' psi) ≫
      ((α_ (pfWhiskerRight eta2 G) (pfWhiskerLeft F' theta2)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (compMapCompRestAfterF6Right A B C eta2 theta2 phi psi).hom) := by
  rw [compMapCompRestAfterF5_hom_head_split_right A B C eta2 theta2 phi psi]

/-- Move Delta through shelled `F6` first, retaining the fixed prefix and
Gamma output. -/
private theorem compMapCompRest_F6_Delta_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((pfWhiskerRightMod G Gamma ▷
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')) ▷
          pfWhiskerLeft F'' psi) ≫
      ((pfWhiskerRight eta2 G ◁
        (pfWhiskerLeftMod F' Delta ▷ pfWhiskerRight phi G')) ▷
          pfWhiskerLeft F'' psi) ≫
      ((α_ (pfWhiskerRight eta2 G) (pfWhiskerLeft F' theta2)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (compMapCompRestAfterF6Right A B C eta2 theta2 phi psi).hom) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((pfWhiskerRightMod G Gamma ▷
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')) ▷
          pfWhiskerLeft F'' psi) ≫
      ((α_ (pfWhiskerRight eta2 G) (pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (((pfWhiskerRight eta2 G ◁ pfWhiskerLeftMod F' Delta) ▷
        pfWhiskerRight phi G') ▷ pfWhiskerLeft F'' psi) ≫
      (compMapCompRestAfterF6Right A B C eta2 theta2 phi psi).hom) := by
  have hDelta := compMapCompRest_hF6DeltaInvMiddleRight_tail A B C
    eta2 Delta phi psi (compMapCompRestAfterF6Right A B C eta2 theta2 phi psi).hom
  have hLifted := congrArg
    (fun m => (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
      pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((pfWhiskerRightMod G Gamma ▷
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')) ▷
          pfWhiskerLeft F'' psi) ≫ m)) hDelta
  simpa only [Category.assoc] using hLifted

/-- Move Gamma through the `theta1`-indexed shelled `F6` after Delta. -/
private theorem compMapCompRest_F6_Gamma_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((pfWhiskerRightMod G Gamma ▷
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')) ▷
          pfWhiskerLeft F'' psi) ≫
      ((α_ (pfWhiskerRight eta2 G) (pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (((pfWhiskerRight eta2 G ◁ pfWhiskerLeftMod F' Delta) ▷
        pfWhiskerRight phi G') ▷ pfWhiskerLeft F'' psi) ≫
      (compMapCompRestAfterF6Right A B C eta2 theta2 phi psi).hom) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (((pfWhiskerRightMod G Gamma ▷ pfWhiskerLeft F' theta1) ▷
        pfWhiskerRight phi G') ▷ pfWhiskerLeft F'' psi) ≫
      (((pfWhiskerRight eta2 G ◁ pfWhiskerLeftMod F' Delta) ▷
        pfWhiskerRight phi G') ▷ pfWhiskerLeft F'' psi) ≫
      (compMapCompRestAfterF6Right A B C eta2 theta2 phi psi).hom) := by
  have hGamma := compMapCompRest_hF6GammaInvLeftRight_tail A B C Gamma phi psi
    ((((pfWhiskerRight eta2 G ◁ pfWhiskerLeftMod F' Delta) ▷
      pfWhiskerRight phi G') ▷ pfWhiskerLeft F'' psi) ≫
      (compMapCompRestAfterF6Right A B C eta2 theta2 phi psi).hom)
  have hLifted := congrArg
    (fun m => (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
      pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫ m)) hGamma
  simpa only [Category.assoc] using hLifted

/-- Expose the final `F7₂` associator after the transported shelled `F6`
block. -/
private theorem compMapCompRest_F7_head_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (((pfWhiskerRightMod G Gamma ▷ pfWhiskerLeft F' theta1) ▷
        pfWhiskerRight phi G') ▷ pfWhiskerLeft F'' psi) ≫
      (((pfWhiskerRight eta2 G ◁ pfWhiskerLeftMod F' Delta) ▷
        pfWhiskerRight phi G') ▷ pfWhiskerLeft F'' psi) ≫
      (compMapCompRestAfterF6Right A B C eta2 theta2 phi psi).hom) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (((pfWhiskerRightMod G Gamma ▷ pfWhiskerLeft F' theta1) ▷
        pfWhiskerRight phi G') ▷ pfWhiskerLeft F'' psi) ≫
      (((pfWhiskerRight eta2 G ◁ pfWhiskerLeftMod F' Delta) ▷
        pfWhiskerRight phi G') ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta2 G ≫ pfWhiskerLeft F' theta2)
        (pfWhiskerRight phi G') (pfWhiskerLeft F'' psi)).hom) := rfl


/-- Right `Rest₂` `F7₂` Gamma associator run:
moves `Γ` past `F7₂` via left orientation, with the `Δ`-side held
at `θ₁`.

`F7₂.hom = (α_ (X₂ ≫ L'₂) Y' l).hom` (sixth `compMapCompRest`
factor), where `Xᵢ := pfWhiskerRight ηᵢ G`,
`L'ᵢ := pfWhiskerLeft F' θᵢ`, `Y' := pfWhiskerRight φ G'`,
`l := pfWhiskerLeft F'' ψ`. At this `Γ` occurrence the first
argument is the mixed composite `X₂ ≫ L'₁`, so the moving 2-cell
is the composite `pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁`;
this is exactly `Bicategory.associator_naturality_left` at
`η := pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁`, `g := Y'`,
`h := l`; the composite sits in the lemma's first slot,
which takes a general 2-cell. The target
`X₂ ≫ L'₁` is the mixed intermediate index shared with the `Δ`
run below: the pair chains `X₁ ≫ L'₁ → X₂ ≫ L'₁ → X₂ ≫ L'₂` in
two sequential left steps.

Endpoints: `{η₁ η₂ : F ⟶ F'}`, `{θ₁ : G ⟶ G'}`,
`(Γ : η₁ ⟶ η₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the
unprimed `Hom B C` base. All `≫`-chains right-nested; `◁`/`▷`
precedence as in the left helper. Closed by single-fire
`Bicategory.associator_naturality_left`. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF7GammaLeftRight {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {η₁ η₂ : F ⟶ F'} {θ₁ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    ((pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁) ▷
      pfWhiskerRight φ G' ▷ pfWhiskerLeft F'' ψ) ≫
      (α_ (pfWhiskerRight η₂ G ≫ pfWhiskerLeft F' θ₁)
        (pfWhiskerRight φ G') (pfWhiskerLeft F'' ψ)).hom =
    (α_ (pfWhiskerRight η₁ G ≫ pfWhiskerLeft F' θ₁)
      (pfWhiskerRight φ G') (pfWhiskerLeft F'' ψ)).hom ≫
      (pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁) ▷
        (pfWhiskerRight φ G' ≫ pfWhiskerLeft F'' ψ) :=
  Bicategory.associator_naturality_left _ _ _

/-- Tail-parametric lift of the right `Rest₂` `F7₂` Gamma associator run: the bare
`compMapCompRest_hF7GammaLeftRight`
equation postcomposed with the remaining `Rest` tail.

The occurrence is right-associated (`P ≫ F7 ≫ tail`), so the closed bare
run is not a syntactic subterm; postcomposing it with `tail` and
reassociating closes the goal. The run is bare (no `▷ l` shell:
`F7₂.hom` is the bare outer `(α_ (X₂ ≫ L'₂) Y' l).hom`, not a whiskered
`.symm` projection as in `F6`, per the bare run): the moving 2-cell is
the composite `pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁` at the mixed
first argument `X₂ ≫ L'₁` (left orientation, `Δ`-side held at `θ₁`).

Endpoints: `{η₁ η₂ : F ⟶ F'}`, `{θ₁ : G ⟶ G'}`,
`(Γ : η₁ ⟶ η₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the
unprimed `Hom B C` base. `{X} (tail : … ⟶ X)` parameterizes the exact
remaining `Rest` tail (post-`F7` remainder, instantiated at assembly)
with a fully typed 1-cell target: the bare-RHS target
`(X₂ ≫ L'₁) ≫ (Y' ≫ l)`, which carries `η₂` since `Γ` has moved past
`F7` at held `θ₁` (at the mixed intermediate index shared with the
`Δ` run). All `≫`-chains right-nested (`Category.assoc`
orientation); `◁` is right-associative, `▷` left-associative, as in
the bare run. Closed by single-fire `congrArg (· ≫ tail)` over the
bare run plus narrow `simpa only [Category.assoc]` reassociation only.
This is not the full
private `compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF7GammaLeftRight_tail {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {η₁ η₂ : F ⟶ F'} {θ₁ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'')
    {X} (tail : ((pfWhiskerRight η₂ G ≫ pfWhiskerLeft F' θ₁) ≫
      (pfWhiskerRight φ G' ≫ pfWhiskerLeft F'' ψ)) ⟶ X) :
    (((pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁) ▷
      pfWhiskerRight φ G' ▷ pfWhiskerLeft F'' ψ) ≫
      (α_ (pfWhiskerRight η₂ G ≫ pfWhiskerLeft F' θ₁)
        (pfWhiskerRight φ G') (pfWhiskerLeft F'' ψ)).hom ≫
      tail) =
    ((α_ (pfWhiskerRight η₁ G ≫ pfWhiskerLeft F' θ₁)
      (pfWhiskerRight φ G') (pfWhiskerLeft F'' ψ)).hom ≫
      (pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁) ▷
        (pfWhiskerRight φ G' ≫ pfWhiskerLeft F'' ψ) ≫
      tail) := by
  have h := congrArg (· ≫ tail)
    (compMapCompRest_hF7GammaLeftRight A B C Γ φ ψ)
  simpa only [Category.assoc] using h

/-- Right `Rest₂` `F7₂` Delta associator run:
moves `Δ` past `F7₂` via left orientation, with the `Γ`-side held
at `η₂`.

`F7₂.hom = (α_ (X₂ ≫ L'₂) Y' l).hom` (sixth `compMapCompRest`
factor), with `X₂`, `L'ᵢ`, `Y'`, `l` as in the `Γ`
run above. `Δ` varies the right half of the composite first
argument, so the moving 2-cell is the composite
`pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ`; this is exactly
`Bicategory.associator_naturality_left` at
`η := pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ`, `g := Y'`,
`h := l`; the composite again lies in the first slot. The source `X₂ ≫ L'₁` is the mixed
intermediate index shared with the `Γ` run above.

Endpoints: `{θ₁ θ₂ : G ⟶ G'}`, `(η₂ : F ⟶ F')`,
`(Δ : θ₁ ⟶ θ₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the
unprimed `Hom B C` base. All `≫`-chains right-nested;
`◁` is right-associative, `▷` left-associative, as in the left
helper. Closed by single-fire
`Bicategory.associator_naturality_left`. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF7DeltaLeftRight {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {θ₁ θ₂ : G ⟶ G'}
    (η₂ : F ⟶ F') (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    (((pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ) ▷
      pfWhiskerRight φ G') ▷ pfWhiskerLeft F'' ψ) ≫
      (α_ (pfWhiskerRight η₂ G ≫ pfWhiskerLeft F' θ₂)
        (pfWhiskerRight φ G') (pfWhiskerLeft F'' ψ)).hom =
    (α_ (pfWhiskerRight η₂ G ≫ pfWhiskerLeft F' θ₁)
      (pfWhiskerRight φ G') (pfWhiskerLeft F'' ψ)).hom ≫
      (pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ) ▷
        (pfWhiskerRight φ G' ≫ pfWhiskerLeft F'' ψ) :=
  Bicategory.associator_naturality_left _ _ _

/-- Tail-parametric lift of the right `Rest₂` `F7₂` Delta associator run: the bare
`compMapCompRest_hF7DeltaLeftRight`
equation postcomposed with the remaining `Rest` tail.

The occurrence is right-associated (`P ≫ F7 ≫ tail`), so the closed bare
run is not a syntactic subterm; postcomposing it with `tail` and
reassociating closes the goal. The run is bare (no `▷ l` shell:
`F7₂.hom` is the bare outer `(α_ (X₂ ≫ L'₂) Y' l).hom`, not a whiskered
`.symm` projection as in `F6`, per the bare run): the moving 2-cell is
the composite `pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ` at the mixed
first argument `X₂ ≫ L'₁` (left orientation, `Γ`-side held at `η₂`).

Endpoints: `{θ₁ θ₂ : G ⟶ G'}`, `(η₂ : F ⟶ F')`,
`(Δ : θ₁ ⟶ θ₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the
unprimed `Hom B C` base. `{X} (tail : … ⟶ X)` parameterizes the exact
remaining `Rest` tail (post-`F7` remainder, instantiated at assembly)
with a fully typed 1-cell target: the bare-RHS target
`(X₂ ≫ L'₂) ≫ (Y' ≫ l)`, which carries `θ₂` since `Δ` has moved past
`F7` at held `η₂` (at the mixed intermediate index shared with the
`Γ` run, independently of the Gamma tail's `η₂`-at-`θ₁` target). All
`≫`-chains right-nested (`Category.assoc`
orientation); `◁` is right-associative, `▷` left-associative, as in
the bare run. Closed by single-fire `congrArg (· ≫ tail)` over the
bare run plus narrow `simpa only [Category.assoc]` reassociation only.
This is not the full
private `compMapComp_nat_right` assembly. -/
private theorem compMapCompRest_hF7DeltaLeftRight_tail {F F' F'' : Hom A B}
    {G G' G'' : Hom B C} {θ₁ θ₂ : G ⟶ G'}
    (η₂ : F ⟶ F') (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'')
    {X} (tail : ((pfWhiskerRight η₂ G ≫ pfWhiskerLeft F' θ₂) ≫
      (pfWhiskerRight φ G' ≫ pfWhiskerLeft F'' ψ)) ⟶ X) :
    ((((pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ) ▷
      pfWhiskerRight φ G') ▷ pfWhiskerLeft F'' ψ) ≫
      (α_ (pfWhiskerRight η₂ G ≫ pfWhiskerLeft F' θ₂)
        (pfWhiskerRight φ G') (pfWhiskerLeft F'' ψ)).hom ≫
      tail) =
    ((α_ (pfWhiskerRight η₂ G ≫ pfWhiskerLeft F' θ₁)
      (pfWhiskerRight φ G') (pfWhiskerLeft F'' ψ)).hom ≫
      (pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ) ▷
        (pfWhiskerRight φ G' ≫ pfWhiskerLeft F'' ψ) ≫
      tail) := by
  have h := congrArg (· ≫ tail)
    (compMapCompRest_hF7DeltaLeftRight A B C η₂ Δ φ ψ)
  simpa only [Category.assoc] using h

/-- Move Delta through the final `F7` associator first, retaining the fixed
prefix and Gamma output. -/
private theorem compMapCompRest_F7_Delta_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (((pfWhiskerRightMod G Gamma ▷ pfWhiskerLeft F' theta1) ▷
        pfWhiskerRight phi G') ▷ pfWhiskerLeft F'' psi) ≫
      (((pfWhiskerRight eta2 G ◁ pfWhiskerLeftMod F' Delta) ▷
        pfWhiskerRight phi G') ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta2 G ≫ pfWhiskerLeft F' theta2)
        (pfWhiskerRight phi G') (pfWhiskerLeft F'' psi)).hom) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (((pfWhiskerRightMod G Gamma ▷ pfWhiskerLeft F' theta1) ▷
        pfWhiskerRight phi G') ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta2 G ≫ pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G') (pfWhiskerLeft F'' psi)).hom ≫
      ((pfWhiskerRight eta2 G ◁ pfWhiskerLeftMod F' Delta) ▷
        (pfWhiskerRight phi G' ≫ pfWhiskerLeft F'' psi))) := by
  have hDelta := compMapCompRest_hF7DeltaLeftRight A B C eta2 Delta phi psi
  have hLifted := congrArg
    (fun m => (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
      pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (((pfWhiskerRightMod G Gamma ▷ pfWhiskerLeft F' theta1) ▷
        pfWhiskerRight phi G') ▷ pfWhiskerLeft F'' psi) ≫ m)) hDelta
  simpa only [Category.assoc] using hLifted

/-- Move Gamma through the `theta1`-indexed final `F7` after Delta. -/
private theorem compMapCompRest_F7_Gamma_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (((pfWhiskerRightMod G Gamma ▷ pfWhiskerLeft F' theta1) ▷
        pfWhiskerRight phi G') ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta2 G ≫ pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G') (pfWhiskerLeft F'' psi)).hom ≫
      ((pfWhiskerRight eta2 G ◁ pfWhiskerLeftMod F' Delta) ▷
        (pfWhiskerRight phi G' ≫ pfWhiskerLeft F'' psi))) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G') (pfWhiskerLeft F'' psi)).hom ≫
      ((pfWhiskerRightMod G Gamma ▷ pfWhiskerLeft F' theta1) ▷
        (pfWhiskerRight phi G' ≫ pfWhiskerLeft F'' psi)) ≫
      ((pfWhiskerRight eta2 G ◁ pfWhiskerLeftMod F' Delta) ▷
        (pfWhiskerRight phi G' ≫ pfWhiskerLeft F'' psi))) := by
  have hGamma := compMapCompRest_hF7GammaLeftRight_tail A B C Gamma phi psi
    ((pfWhiskerRight eta2 G ◁ pfWhiskerLeftMod F' Delta) ▷
      (pfWhiskerRight phi G' ≫ pfWhiskerLeft F'' psi))
  have hLifted := congrArg
    (fun m => (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
      pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫ m)) hGamma
  simpa only [Category.assoc] using hLifted

/-- Component hom exit for the right `Rest₂` interchanger factor:
the `.hom` projection of
`whiskerRightIso (interchanger φ θ₂) (pfWhiskerLeft F'' ψ)` at an object.

The `whiskerRightIso (interchanger η' θ) (pfWhiskerLeft F'' θ')` factor of
`compMapCompRest` dresses the interchanger by the `ψ`-shell; this exit
projects its `.hom` component onto the exact inner occurrence
`(θ₂.naturality (φ.app a)).hom ▷ ψ.app _` feeding the `Δ`-block of the
component lifts (`interchanger_nat_right_dressed_app`,
`delta_pshell_naturality_middle_app` and their `whiskerLeft` transports).

Endpoints: `(φ : F' ⟶ F'')`, `(θ₂ : G ⟶ G')`, `(ψ : G' ⟶ G'')`,
`(a : A)`. Closed by single-fire `simp only [whiskerRightIso_hom,
StrongTrans.whiskerRight_as_app, interchanger_hom_app, pfWhiskerLeft_app]`
(each name has codebase precedent: `whiskerRightIso_hom` at the Step1
exits, `StrongTrans.whiskerRight_as_app` at
`pfWhiskerRightMod_whiskerRight_app`, the `interchanger_*_app` simp pair in
`Interchange`, and the `pfWhiskerLeft_app` simps projection paralleling
`pfWhiskerRight_app`).
This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem interchanger_hom_shell_exit_right_app {F' F'' : Hom A B}
    {G G' G'' : Hom B C} (φ : F' ⟶ F'') (θ₂ : G ⟶ G') (ψ : G' ⟶ G'')
    (a : A) :
    ((whiskerRightIso (interchanger φ θ₂) (pfWhiskerLeft F'' ψ)).hom).as.app a =
      (θ₂.naturality (φ.app a)).hom ▷
        ψ.app ((F'' : A ⥤ᵖ B).obj a) := by
  simp only [whiskerRightIso_hom, StrongTrans.whiskerRight_as_app,
    interchanger_hom_app]
  rfl

/-- Component inverse exit for the right `Rest₂` interchanger factor:
the `.inv` projection of
`whiskerRightIso (interchanger φ θ₂) (pfWhiskerLeft F'' ψ)` at an object.

Inverse mirror of `interchanger_hom_shell_exit_right_app`, exposing
`(θ₂.naturality (φ.app a)).inv ▷ ψ.app _` for the
`(compMapCompRest _).inv` tail (via `compMapComp_inv_app`), which the
hom half alone cannot rewrite. Same endpoints and occurrence discipline;
closed by the `whiskerRightIso_inv` / `interchanger_inv_app` mirror of the
hom closer. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem interchanger_inv_shell_exit_right_app {F' F'' : Hom A B}
    {G G' G'' : Hom B C} (φ : F' ⟶ F'') (θ₂ : G ⟶ G') (ψ : G' ⟶ G'')
    (a : A) :
    ((whiskerRightIso (interchanger φ θ₂) (pfWhiskerLeft F'' ψ)).inv).as.app a =
      (θ₂.naturality (φ.app a)).inv ▷
        ψ.app ((F'' : A ⥤ᵖ B).obj a) := by
  simp only [whiskerRightIso_inv, StrongTrans.whiskerRight_as_app,
    interchanger_inv_app]
  rfl

/-- F4 level bridge on the right, at components: the transformation-level F4
occurrence of `Rest₂ = compMapCompRest η₂ θ₂ φ ψ` (third `Rest` factor:
`whiskerLeftIso (pfWhiskerRight η₂ G)`
`(whiskerRightIso (interchanger φ θ₂) (pfWhiskerLeft F'' ψ))`),
framed by the outer `M ◁ ·` spine and postcomposed with the post-F4 `Rest₂`
suffix `tail`, equals the component split spine of
`interchanger_nat_right_dressed_app` under the same frames.

The LHS keeps exactly one folded subterm: the F4 inner
`((whiskerRightIso (interchanger φ θ₂) (pfWhiskerLeft F'' ψ)).hom).as.app a`,
which the exit `interchanger_hom_shell_exit_right_app`
unfolds to `(θ₂.naturality (φ.app a)).hom ▷ ψ.app _`. Everything else is
distributed verbatim from `interchanger_nat_right_dressed_app`, under the `M`
frame of `interchanger_nat_right_dressed_app_whiskerLeft` and the `fold_tail`
postcomposition pattern of `compMapCompRestNatPrefix_fold_tail` (so `≫ tail`
sits outside the `M ◁ ·` spine, with the source 1-cell right-nested to match
the `M ◁ ·` target and `X` the target 1-cell). Uniform right `(Γ Δ φ ψ)`
binder order. Effective signature takes the nine independent bicategory universe levels
explicit-first. Not the full private `compMapComp_nat_right` assembly; no
public law touched. -/
private theorem compMapCompRest_F4_level_bridge_right_app
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {η₁ η₂ : F ⟶ F'} {θ₁ θ₂ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'')
    (a : A) {W : C}
    (M : W ⟶ (G : B ⥤ᵖ C).obj ((F : A ⥤ᵖ B).obj a))
    {X : W ⟶ (G'' : B ⥤ᵖ C).obj ((F'' : A ⥤ᵖ B).obj a)}
    (tail : (M ≫ (G.map (η₂.app a) ≫
      ((θ₂.app ((F' : A ⥤ᵖ B).obj a) ≫ G'.map (φ.app a)) ≫
        ψ.app ((F'' : A ⥤ᵖ B).obj a)))) ⟶ X) :
    (((M ◁ ((G.map₂ (Γ.as.app a) ▷
        (G.map (φ.app a) ≫ (θ₁.app ((F'' : A ⥤ᵖ B).obj a) ≫
          ψ.app ((F'' : A ⥤ᵖ B).obj a)))) ≫
      (G.map (η₂.app a) ◁
        ((G.map (φ.app a) ◁
            (Δ.as.app ((F'' : A ⥤ᵖ B).obj a) ▷
              ψ.app ((F'' : A ⥤ᵖ B).obj a))) ≫
          (α_ (G.map (φ.app a)) (θ₂.app ((F'' : A ⥤ᵖ B).obj a))
            (ψ.app ((F'' : A ⥤ᵖ B).obj a))).inv ≫
          ((whiskerRightIso (interchanger φ θ₂)
            (pfWhiskerLeft F'' ψ)).hom).as.app a)))) ≫ tail)) =
    (((M ◁ ((G.map (η₁.app a) ◁
        ((G.map (φ.app a) ◁
            (Δ.as.app ((F'' : A ⥤ᵖ B).obj a) ▷
              ψ.app ((F'' : A ⥤ᵖ B).obj a))) ≫
          (α_ (G.map (φ.app a)) (θ₂.app ((F'' : A ⥤ᵖ B).obj a))
            (ψ.app ((F'' : A ⥤ᵖ B).obj a))).inv ≫
          ((θ₂.naturality (φ.app a)).hom ▷
            ψ.app ((F'' : A ⥤ᵖ B).obj a)))) ≫
        (G.map₂ (Γ.as.app a) ▷
          ((θ₂.app ((F' : A ⥤ᵖ B).obj a) ≫ G'.map (φ.app a)) ≫
            ψ.app ((F'' : A ⥤ᵖ B).obj a))))) ≫ tail)) := by
  rw [interchanger_hom_shell_exit_right_app A B C φ θ₂ ψ a]
  exact congrArg (· ≫ tail)
    (interchanger_nat_right_dressed_app_whiskerLeft A B C Γ Δ φ ψ a M)

/-- Right entry split of `hcompMod` under fixed second pair (`hHcomp_right`): `hcompMod (Γ ▷ φ) (Δ ▷
ψ)` is definitionally the `rfl`-split pair
`(A ▷ P₁) ≫ (R₂ ◁ D)`, mirror of the left `hHcomp` inside
`compMapComp_nat_left`.

Endpoints: `{η₁ η₂ : F ⟶ F'}`, `{θ₁ θ₂ : G ⟶ G'}`,
`(Γ : η₁ ⟶ η₂)`, `(Δ : θ₁ ⟶ θ₂)`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`,
with `A := pfWhiskerRightMod G (Γ ▷ φ)`,
`R₂ := pfWhiskerRight (η₂ ≫ φ) G`, `D := pfWhiskerLeftMod F'' (Δ ▷ ψ)`,
`P₁ := pfWhiskerLeft F'' (θ₁ ≫ ψ)`, exactly as in
`compMapCompStep1_nat_dressed_right`. All `≫`-chains right-nested
(`Category.assoc` orientation). Closed by `rfl` over the `hcompMod`
definition only. This is not the full private
`compMapComp_nat_right` assembly. -/
private theorem compMapComp_hHcomp_right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    {η₁ η₂ : F ⟶ F'} {θ₁ θ₂ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    hcompMod (Γ ▷ φ) (Δ ▷ ψ) =
      (pfWhiskerRightMod G (Γ ▷ φ) ▷ pfWhiskerLeft F'' (θ₁ ≫ ψ)) ≫
        (pfWhiskerRight (η₂ ≫ φ) G ◁ pfWhiskerLeftMod F'' (Δ ▷ ψ)) := rfl

/-- Right `Core₂'` hom split (`hCore2` analogue): the `Step1 ≪≫ Rest`
pasting at the right-variance `C₂'` index splits on `.hom`.

`C₂' := compMapCompCore A B C η₂ θ₂ φ ψ` with `(η₂ : F ⟶ F')`,
`(θ₂ : G ⟶ G')`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; the RHS keeps the
`Step1₂.hom` projection (see `compMapCompStep1_hom_shell_exit_right`
and `compMapCompStep1_nat_dressed_right`) contiguous with the `Rest₂.hom`
tail used by `compMapCompStep1_nat_dressed_right_ctx` and
`compMapCompRest_right_shell_distrib`. All `≫`-chains right-nested.
Closed by `rfl` after definitional reduction of `compMapCompCore`, keeping
`Step1` and `Rest` folded and mirroring the left `hCore1`/`hCore2`
pair inside `compMapComp_nat_left`; the seven-factor `compMapComp` /
`compMapCompApp` equivalence stays folded. Compositor factors untouched;
This is not the full private `compMapComp_nat_right`
assembly. -/
private theorem compMapCompCore_hom_split_right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (η₂ : F ⟶ F') (θ₂ : G ⟶ G') (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    (compMapCompCore A B C η₂ θ₂ φ ψ).hom =
      (compMapCompStep1 A B C η₂ θ₂ φ ψ).hom ≫
        (compMapCompRest A B C η₂ θ₂ φ ψ).hom := rfl

/-- Right `Core₁'` hom split (`hCore1` analogue): the `Step1 ≪≫ Rest`
pasting at the right-variance `C₁'` index splits on `.hom`.

`C₁' := compMapCompCore A B C η₁ θ₁ φ ψ` with `(η₁ : F ⟶ F')`,
`(θ₁ : G ⟶ G')`, `(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; the RHS keeps the
`Step1₁.hom` projection contiguous with the `Rest₁.hom` tail that
frames the right-hand side of the named `compMapComp_nat_right`
statement (`C₁'.hom ≫ hcompMod Γ Δ ▷ hcomp φ ψ`). Verbatim mirror of
`compMapCompCore_hom_split_right` (the `C₂'` split) with the
first-pair index renamed: all `≫`-chains right-nested. Closed by `rfl`
after definitional reduction of `compMapCompCore`, keeping `Step1` and `Rest`
folded and mirroring the left `hCore1`/`hCore2` pair inside
`compMapComp_nat_left`; the seven-factor `compMapComp` /
`compMapCompApp` equivalence stays folded. Compositor factors untouched;
This is not the full private `compMapComp_nat_right`
assembly. -/
private theorem compMapCompCore_hom_split_right_C1 {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    (η₁ : F ⟶ F') (θ₁ : G ⟶ G') (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    (compMapCompCore A B C η₁ θ₁ φ ψ).hom =
      (compMapCompStep1 A B C η₁ θ₁ φ ψ).hom ≫
        (compMapCompRest A B C η₁ θ₁ φ ψ).hom := rfl

/-- Right `hHcompModFold` analogue: the fully distributed `Γ`/`Δ` pair
under the folded second-pair `hcomp` folds back to the private-theorem trailing
`hcompMod Γ Δ ▷ hcomp φ ψ`, mirror of the left `hHcompModFold` inside
`compMapComp_nat_left`.

LHS is verbatim the `F7` RHS pair (`compMapCompRest_hF7GammaLeftRight` /
`compMapCompRest_hF7DeltaLeftRight` RHS second factors): `A ▷ (Y' ≫ l)` followed
by `B ▷ (Y' ≫ l)` with `A := pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁`,
`B := pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ`,
`Y' := pfWhiskerRight φ G'`, `l := pfWhiskerLeft F'' ψ`; RHS is the folded
`hcompMod Γ Δ ▷ hcomp φ ψ` trailing of the named `compMapComp_nat_right`
statement (`C₁'.hom ≫ hcompMod Γ Δ ▷ hcomp φ ψ`). Endpoints:
`{η₁ η₂ : F ⟶ F'}`, `{θ₁ θ₂ : G ⟶ G'}`, `(Γ : η₁ ⟶ η₂)`, `(Δ : θ₁ ⟶ θ₂)`,
`(φ : F' ⟶ F'')`, `(ψ : G' ⟶ G'')`; `G` is the unprimed `Hom B C` base, `F'`
the middle `Hom A B` base, `G'` the middle `Hom B C` base, `F''` the target
`Hom A B` base. All `≫`-chains right-nested (`Category.assoc` orientation);
`◁` is right-associative, `▷` left-associative, as in the `F7` leaves. Closed
by single-fire `rw [← Bicategory.comp_whiskerRight]` plus `rfl` over the
`hcompMod` definition (`Interchange.lean`) and the reducible `hcomp`
abbrev, mirroring the left `← Bicategory.whiskerLeft_comp` plus `rfl`.
Occurrence-valid: the single `(· ▷ _) ≫ (· ▷ _)` pair with shared
`(Y' ≫ l)` fires exactly once and cannot loop. Compositor factors untouched;
This is not the full private `compMapComp_nat_right`
assembly. -/
private theorem compMapComp_hHcompModFold_right {F F' F'' : Hom A B}
    {G G' G'' : Hom B C}
    {η₁ η₂ : F ⟶ F'} {θ₁ θ₂ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    (((pfWhiskerRightMod G Γ ▷ pfWhiskerLeft F' θ₁) ▷
        (pfWhiskerRight φ G' ≫ pfWhiskerLeft F'' ψ)) ≫
      ((pfWhiskerRight η₂ G ◁ pfWhiskerLeftMod F' Δ) ▷
        (pfWhiskerRight φ G' ≫ pfWhiskerLeft F'' ψ))) =
    hcompMod Γ Δ ▷ hcomp φ ψ := by
  rw [← Bicategory.comp_whiskerRight]
  rfl

/-- Fold the final Gamma/Delta pair to
`hcompMod Gamma Delta ▷ hcomp phi psi`.

The remaining prefix is the explicit pentagon-normalized spelling of
`Step1₁.hom ≫ Rest₁.hom`: `F4`--`F7` must be folded back into the named
suffixes and the three-factor pentagon word rewritten forward to `F2₁ ≫ F3₁`
before `compMapCompCore_hom_split_right_C1` can close the final boundary. -/
private theorem compMapCompRest_final_fold_ctx_right
    {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {eta1 eta2 : F ⟶ F'} {theta1 theta2 : G ⟶ G'}
    (Gamma : eta1 ⟶ eta2) (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') :
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G') (pfWhiskerLeft F'' psi)).hom ≫
      ((pfWhiskerRightMod G Gamma ▷ pfWhiskerLeft F' theta1) ▷
        (pfWhiskerRight phi G' ≫ pfWhiskerLeft F'' psi)) ≫
      ((pfWhiskerRight eta2 G ◁ pfWhiskerLeftMod F' Delta) ▷
        (pfWhiskerRight phi G' ≫ pfWhiskerLeft F'' psi))) =
    (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
        pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G') (pfWhiskerLeft F'' psi)).hom ≫
      (hcompMod Gamma Delta ▷ hcomp phi psi)) := by
  have hFold := compMapComp_hHcompModFold_right A B C Gamma Delta phi psi
  have hLifted := congrArg
    (fun m => (((pfWhiskerRightVcomp (η := eta1) (η' := phi) (H := G)).hom ▷
      pfWhiskerLeft F'' (theta1 ≫ psi)) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1) (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerRight phi G)
        (pfWhiskerLeft F'' theta1)).hom ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerRight phi G ≫ pfWhiskerLeft F'' theta1)
        (pfWhiskerLeft F'' psi)).hom ≫
      (pfWhiskerRight eta1 G ◁
        ((interchanger phi theta1).hom ▷ pfWhiskerLeft F'' psi)) ≫
      (α_ (pfWhiskerRight eta1 G)
        (pfWhiskerLeft F' theta1 ≫ pfWhiskerRight phi G')
        (pfWhiskerLeft F'' psi)).inv ≫
      ((α_ (pfWhiskerRight eta1 G) (pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G')).inv ▷ pfWhiskerLeft F'' psi) ≫
      (α_ (pfWhiskerRight eta1 G ≫ pfWhiskerLeft F' theta1)
        (pfWhiskerRight phi G') (pfWhiskerLeft F'' psi)).hom ≫ m)) hFold
  simpa only [Category.assoc] using hLifted


/-- Split the inverse `G.mapComp` shell around the Delta component and expose
the `psi`-shelled naturality block of `theta2` under `G.map (eta2.app a)`.

The proof moves the inverse compositor past Delta by whisker exchange, cancels
it against the following compositor hom, applies associator naturality on the
right, and folds the three remaining left-whiskered factors. -/
private theorem mapComp_delta_shell_right_app
    {F F' F'' : Hom A B} {G G' G'' : Hom B C} {theta1 theta2 : G ⟶ G'}
    (eta2 : F ⟶ F') (Delta : theta1 ⟶ theta2)
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') (a : A) :
    (((G.mapComp (eta2.app a) (phi.app a)).inv ▷
          (theta1.app ((F'' : A ⥤ᵖ B).obj a) ≫
            psi.app ((F'' : A ⥤ᵖ B).obj a))) ≫
      (G.map (eta2.app a ≫ phi.app a) ◁
        (Delta.as.app ((F'' : A ⥤ᵖ B).obj a) ▷
          psi.app ((F'' : A ⥤ᵖ B).obj a))) ≫
      ((G.mapComp (eta2.app a) (phi.app a)).hom ▷
        (theta2.app ((F'' : A ⥤ᵖ B).obj a) ≫
          psi.app ((F'' : A ⥤ᵖ B).obj a))) ≫
      (α_ (G.map (eta2.app a)) (G.map (phi.app a))
        (theta2.app ((F'' : A ⥤ᵖ B).obj a) ≫
          psi.app ((F'' : A ⥤ᵖ B).obj a))).hom ≫
      (G.map (eta2.app a) ◁
        (α_ (G.map (phi.app a)) (theta2.app ((F'' : A ⥤ᵖ B).obj a))
          (psi.app ((F'' : A ⥤ᵖ B).obj a))).inv) ≫
      (G.map (eta2.app a) ◁
        ((theta2.naturality (phi.app a)).hom ▷
          psi.app ((F'' : A ⥤ᵖ B).obj a)))) =
    ((α_ (G.map (eta2.app a)) (G.map (phi.app a))
        (theta1.app ((F'' : A ⥤ᵖ B).obj a) ≫
          psi.app ((F'' : A ⥤ᵖ B).obj a))).hom ≫
      (G.map (eta2.app a) ◁
        ((G.map (phi.app a) ◁
            (Delta.as.app ((F'' : A ⥤ᵖ B).obj a) ▷
              psi.app ((F'' : A ⥤ᵖ B).obj a))) ≫
          (α_ (G.map (phi.app a)) (theta2.app ((F'' : A ⥤ᵖ B).obj a))
            (psi.app ((F'' : A ⥤ᵖ B).obj a))).inv ≫
          ((theta2.naturality (phi.app a)).hom ▷
            psi.app ((F'' : A ⥤ᵖ B).obj a))))) := by
  rw [← Bicategory.whisker_exchange_assoc]
  simp only [Bicategory.inv_hom_whiskerRight_assoc]
  rw [Bicategory.associator_naturality_right_assoc]
  simp only [← Bicategory.whiskerLeft_comp]

/-- Move the Gamma component through the outer associator of the split
`G.mapComp` spine, producing the combined right-whisker factor used by
`interchanger_nat_right_dressed_app`. -/
private theorem map₂_gamma_associator_right_app
    {F F' F'' : Hom A B} {G G' G'' : Hom B C} {eta1 eta2 : F ⟶ F'}
    (Gamma : eta1 ⟶ eta2) (theta1 : G ⟶ G')
    (phi : F' ⟶ F'') (psi : G' ⟶ G'') (a : A) :
    (((G.map₂ (Gamma.as.app a) ▷ G.map (phi.app a)) ▷
        (theta1.app ((F'' : A ⥤ᵖ B).obj a) ≫
          psi.app ((F'' : A ⥤ᵖ B).obj a))) ≫
      (α_ (G.map (eta2.app a)) (G.map (phi.app a))
        (theta1.app ((F'' : A ⥤ᵖ B).obj a) ≫
          psi.app ((F'' : A ⥤ᵖ B).obj a))).hom) =
    ((α_ (G.map (eta1.app a)) (G.map (phi.app a))
        (theta1.app ((F'' : A ⥤ᵖ B).obj a) ≫
          psi.app ((F'' : A ⥤ᵖ B).obj a))).hom ≫
      G.map₂ (Gamma.as.app a) ▷
        (G.map (phi.app a) ≫
          (theta1.app ((F'' : A ⥤ᵖ B).obj a) ≫
            psi.app ((F'' : A ⥤ᵖ B).obj a)))) :=
  Bicategory.associator_naturality_left _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Modification-level naturality of the compositor on the right, assembled
from the `Step1`/`Rest` transport equalities. -/
private theorem compMapComp_nat_right {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {η₁ η₂ : F ⟶ F'} {θ₁ θ₂ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    hcompMod (Γ ▷ φ) (Δ ▷ ψ) ≫ (compMapComp A B C η₂ θ₂ φ ψ).hom =
      (compMapComp A B C η₁ θ₁ φ ψ).hom ≫ (hcompMod Γ Δ ▷ hcomp φ ψ) := by
  have e₁ : compMapComp A B C η₁ θ₁ φ ψ =
      compMapCompCore A B C η₁ θ₁ φ ψ := rfl
  have e₂ : compMapComp A B C η₂ θ₂ φ ψ =
      compMapCompCore A B C η₂ θ₂ φ ψ := rfl
  rw [e₁, e₂]
  rw [compMapComp_hHcomp_right A B C Γ Δ φ ψ]
  rw [compMapCompCore_hom_split_right A B C η₂ θ₂ φ ψ]
  rw [compMapCompStep1_hom_shell_exit_right A B C η₂ θ₂ φ ψ]
  simp only [Category.assoc]
  have hStep1 := compMapCompStep1_nat_dressed_right_ctx A B C Γ Δ φ ψ
  simp only [Category.assoc] at hStep1
  rw [hStep1]
  have hShell := compMapCompStep1_ctx_shell_chain_right A B C Γ Δ φ ψ
  simp only [Category.assoc] at hShell
  rw [hShell]
  have hP1 := compMapCompStep1_P1_split_ctx_right A B C Γ Δ φ ψ
  simp only [Category.assoc] at hP1
  rw [hP1]
  have hD := compMapCompStep1_D_split_ctx_right A B C Γ Δ φ ψ
  simp only [Category.assoc] at hD
  rw [hD]
  have hRestHead := compMapCompStep1_D_split_Rest_head_ctx_right A B C Γ Δ φ ψ
  simp only [Category.assoc] at hRestHead
  rw [hRestHead]
  have hF2Delta := compMapCompRest_hF2DeltaRightRight_tail_V1 A B C Γ Δ φ ψ
  simp only [Category.assoc] at hF2Delta
  rw [hF2Delta]
  have hF2Gamma := compMapCompRest_hF2GammaLeftRight_tail_V1 A B C Γ Δ φ ψ
  simp only [Category.assoc] at hF2Gamma
  rw [hF2Gamma]
  have hF3Head := compMapCompRest_F3_head_ctx_right A B C Γ Δ φ ψ
  rw [hF3Head]
  have hF3Mixed := compMapCompRest_F3_mixed_ctx_right A B C Γ Δ φ ψ
  rw [hF3Mixed]
  have hPent := compMapCompRest_hPentRight_reverse_ctx A B C Γ Δ φ ψ
  rw [hPent]
  have hF4Head := compMapCompRest_F4_head_ctx_right A B C Γ Δ φ ψ
  rw [hF4Head]
  have hF4Mixed := compMapCompRest_F4_mixed_ctx_right A B C Γ Δ φ ψ
  rw [hF4Mixed]
  have hF5Head := compMapCompRest_F5_head_ctx_right A B C Γ Δ φ ψ
  rw [hF5Head]
  have hF5Delta := compMapCompRest_F5_Delta_ctx_right A B C Γ Δ φ ψ
  rw [hF5Delta]
  have hF5Gamma := compMapCompRest_F5_Gamma_ctx_right A B C Γ Δ φ ψ
  rw [hF5Gamma]
  have hF6Head := compMapCompRest_F6_head_ctx_right A B C Γ Δ φ ψ
  rw [hF6Head]
  have hF6Delta := compMapCompRest_F6_Delta_ctx_right A B C Γ Δ φ ψ
  rw [hF6Delta]
  have hF6Gamma := compMapCompRest_F6_Gamma_ctx_right A B C Γ Δ φ ψ
  rw [hF6Gamma]
  have hF7Head := compMapCompRest_F7_head_ctx_right A B C Γ Δ φ ψ
  rw [hF7Head]
  have hF7Delta := compMapCompRest_F7_Delta_ctx_right A B C Γ Δ φ ψ
  rw [hF7Delta]
  have hF7Gamma := compMapCompRest_F7_Gamma_ctx_right A B C Γ Δ φ ψ
  rw [hF7Gamma]
  have hFinal := compMapCompRest_final_fold_ctx_right A B C Γ Δ φ ψ
  rw [hFinal]
  have hAfterF6 : (compMapCompRestAfterF6Right A B C η₁ θ₁ φ ψ).hom =
      (α_ (pfWhiskerRight η₁ G ≫ pfWhiskerLeft F' θ₁)
        (pfWhiskerRight φ G') (pfWhiskerLeft F'' ψ)).hom := rfl
  rw [← hAfterF6]
  let tail := hcompMod Γ Δ ▷ hcomp φ ψ
  have hAfterF5 := compMapCompRestAfterF5_hom_head_split_right A B C η₁ θ₁ φ ψ
  have hAfterF5Ctx := congrArg (fun m => m ≫ tail) hAfterF5
  simp only [Category.assoc] at hAfterF5Ctx
  rw [← hAfterF5Ctx]
  have hAfterF4 := compMapCompRestAfterF4_hom_head_split_right A B C η₁ θ₁ φ ψ
  have hAfterF4Ctx := congrArg (fun m => m ≫ tail) hAfterF4
  simp only [Category.assoc] at hAfterF4Ctx
  rw [← hAfterF4Ctx]
  have hAfterF3 := compMapCompRestAfterF3_hom_head_split_right A B C η₁ θ₁ φ ψ
  have hAfterF3Ctx := congrArg (fun m => m ≫ tail) hAfterF3
  simp only [Category.assoc] at hAfterF3Ctx
  rw [← hAfterF3Ctx]
  have hPentSame := compMapCompRest_hPentRight_tail A B C η₁ θ₁ φ ψ
    ((compMapCompRestAfterF3Right A B C η₁ θ₁ φ ψ).hom ≫ tail)
  rw [hPentSame]
  have hAfterF2 := compMapCompRestAfterF2_hom_head_split_right A B C η₁ θ₁ φ ψ
  have hAfterF2Ctx := congrArg (fun m => m ≫ tail) hAfterF2
  simp only [Category.assoc] at hAfterF2Ctx
  rw [← hAfterF2Ctx]
  have hRest := compMapCompRest_hom_head_split_right A B C η₁ θ₁ φ ψ
  have hRestCtx := congrArg (fun m => m ≫ tail) hRest
  simp only [Category.assoc] at hRestCtx
  rw [← hRestCtx]
  rw [← compMapCompStep1_hom_shell_exit_right A B C η₁ θ₁ φ ψ]
  have hCore1 := compMapCompCore_hom_split_right_C1 A B C η₁ θ₁ φ ψ
  have hCore1Ctx := congrArg (fun m => m ≫ tail) hCore1
  simp only [Category.assoc] at hCore1Ctx
  rw [← hCore1Ctx]

set_option backward.isDefEq.respectTransparency false in
/-- Composition preserves right whiskering: mirror of the left law. -/
private theorem compMap₂WhiskerRightLaw {F F' F'' : Hom A B} {G G' G'' : Hom B C}
    {η₁ η₂ : F ⟶ F'} {θ₁ θ₂ : G ⟶ G'}
    (Γ : η₁ ⟶ η₂) (Δ : θ₁ ⟶ θ₂) (φ : F' ⟶ F'') (ψ : G' ⟶ G'') :
    compMap₂ A B C (Γ ▷ φ) (Δ ▷ ψ) =
      (compMapComp A B C η₁ θ₁ φ ψ).hom ≫
        compMap₂ A B C Γ Δ ▷ compMap A B C φ ψ ≫
        (compMapComp A B C η₂ θ₂ φ ψ).inv := by
  rw [← cancel_mono (compMapComp A B C η₂ θ₂ φ ψ).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact compMapComp_nat_right A B C Γ Δ φ ψ

set_option backward.isDefEq.respectTransparency false in
/-- Composition preserves associators: both sides normalize to whiskered
outer-`map₂` associator pastings, which agree by the component law plus
transformation naturality. -/
private theorem compMap₂AssociatorLaw {F F' F'' F''' : Hom A B} {G G' G'' G''' : Hom B C}
    (η₁ : F ⟶ F') (θ₁ : G ⟶ G') (η₂ : F' ⟶ F'') (θ₂ : G' ⟶ G'')
    (η₃ : F'' ⟶ F''') (θ₃ : G'' ⟶ G''') :
    compMap₂ A B C (α_ η₁ η₂ η₃).hom (α_ θ₁ θ₂ θ₃).hom =
      (compMapComp A B C (η₁ ≫ η₂) (θ₁ ≫ θ₂) η₃ θ₃).hom ≫
        (compMapComp A B C η₁ θ₁ η₂ θ₂).hom ▷ compMap A B C η₃ θ₃ ≫
        (α_ (compMap A B C η₁ θ₁) (compMap A B C η₂ θ₂)
          (compMap A B C η₃ θ₃)).hom ≫
        compMap A B C η₁ θ₁ ◁ (compMapComp A B C η₂ θ₂ η₃ θ₃).inv ≫
        (compMapComp A B C η₁ θ₁ (η₂ ≫ η₃) (θ₂ ≫ θ₃)).inv := by
  dsimp only [compMap, compMap₂, StrongTrans.comp_app]
  ext a
  simp only [hcompMod_app, StrongTrans.homCategory_comp_as_app,
    StrongTrans.whiskerRight_as_app, StrongTrans.whiskerLeft_as_app,
    compMapComp_hom_app, compMapComp_inv_app, compMapCompApp,
    StrongTrans.associator_hom_as_app, StrongTrans.comp_app, Iso.trans_hom,
    whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_inv,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  nth_rewrite 1 [G.map₂_associator (η₁.app a) (η₂.app a) (η₃.app a)]
  have hComp := StrongTrans.naturality_comp_inv θ₁ (η₂.app a) (η₃.app a)
  have hGH := StrongTrans.categoryStruct_comp_naturality_hom θ₁ θ₂ (η₃.app a)
  rw [← Category.assoc, hComp, Category.assoc]
  rw [← Category.assoc, hGH, Category.assoc]
  bicat_normalize [StrongTrans.categoryStruct_comp_naturality_inv]

/-- Local identity-component projection with `One.one`-headed LHS, following
the `Pseudofunctor.StrongTrans.id_app'` pattern (kept private: no public API change). -/
private theorem idAppProj {F : Hom A B} (a : A) :
    (𝟙 F : F ⟶ F).app a = 𝟙 (F.obj a) := rfl

/-- Identity-component projection after right whiskering, kept private to
expose the exact `mapId` source in the left-unitor law. -/
private theorem pfWhiskerRightIdAppProj {F : Hom A B} (G : Hom B C) (a : A) :
    (pfWhiskerRight (𝟙 F) G).app a = G.map (𝟙 (F.obj a)) := rfl

/-- Component projection for the right-first horizontal-composite pair. -/
private theorem pfWhiskerPairAppProj {F F' : Hom A B} {G G' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G') (a : A) :
    (pfWhiskerRight η G).app a ≫ (pfWhiskerLeft F' θ).app a =
      G.map (η.app a) ≫ θ.app (F'.obj a) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Unit-comparison hom component, shared by both unitor laws. -/
private theorem compMapIdHomAppProj (F : Hom A B) (G : Hom B C) (a : A) :
    (compMapId A B C F G).hom.as.app a =
      (ρ_ (G.map (𝟙 (F.obj a)))).hom ≫ (G.mapId (F.obj a)).hom := by
  change (ρ_ ((pfWhiskerRight (𝟙 F) G).app a)).hom ≫
    (pfWhiskerRightOne F G).hom.as.app a = _
  simp only [pfWhiskerRightIdAppProj, pfWhiskerRightOne_hom_app]

/-- Specialized compositor hom-component projection at `(𝟙 F, 𝟙 G)` with
`One.one`-headed LHS, analogous to `idAppProj` (kept private: no public API change). -/
private theorem compMapCompIdHomProj {F F' : Hom A B} {G G' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G') (a : A) :
    (compMapComp A B C (𝟙 F) (𝟙 G) η θ).hom.as.app a =
      (compMapCompApp A B C (𝟙 F) (𝟙 G) η θ a).hom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Composition preserves left unitors. -/
private theorem compMap₂LeftUnitorLaw {F F' : Hom A B} {G G' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G') :
    compMap₂ A B C (λ_ η).hom (λ_ θ).hom =
      (compMapComp A B C (𝟙 F) (𝟙 G) η θ).hom ≫
        (compMapId A B C F G).hom ▷ compMap A B C η θ ≫
        (λ_ (compMap A B C η θ)).hom := by
  dsimp only [compMap, compMap₂, StrongTrans.comp_app]
  ext a
  simp only [hcompMod_app, StrongTrans.homCategory_comp_as_app,
    StrongTrans.whiskerRight_as_app, compMapCompIdHomProj,
    compMapCompApp, compMapIdHomAppProj, StrongTrans.leftUnitor_hom_as_app,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    StrongTrans.comp_app,
    idAppProj,
    Bicategory.comp_whiskerRight, Category.assoc]
  nth_rewrite 1 [G.map₂_left_unitor (η.app a)]
  simp only [StrongTrans.categoryStruct_id_naturality_hom]
  simp only [Pseudofunctor.mapComp_id_left_hom]
  simp only [pfWhiskerPairAppProj]
  let M := G.map (𝟙 (F.obj a))
  let X := G.map (η.app a)
  let Y := θ.app (F'.obj a)
  let I₀ := 𝟙 (G.obj (F.obj a))
  let I₁ := 𝟙 (G.obj (F'.obj a))
  let W := I₁ ≫ Y
  let Z := X ≫ Y
  let e := G.mapId (F.obj a)
  have hρ := Bicategory.rightUnitor_naturality e.hom
  have hρCtx := congrArg (fun t => (t ▷ Z) ≫ (λ_ Z).hom) hρ
  simp only [Bicategory.comp_whiskerRight, Category.assoc] at hρCtx
  rw [← hρCtx]
  have hSuffix :
      (((e.hom ▷ X) ≫ (λ_ X).hom) ▷ W) ≫ (X ◁ (λ_ Y).hom) =
        (α_ M X W).hom ≫ (M ◁ (α_ X I₁ Y).inv) ≫
          (M ◁ (((ρ_ X).hom ≫ (λ_ X).inv) ▷ Y)) ≫
          (α_ M (I₀ ≫ X) Y).inv ≫
          (whiskerRightIso (α_ M I₀ X) Y).inv ≫
          (α_ (M ≫ I₀) X Y).hom ≫
          ((e.hom ▷ I₀) ▷ Z) ≫ ((ρ_ I₀).hom ▷ Z) ≫ (λ_ Z).hom := by
    dsimp only [M, X, Y, I₀, I₁, W, Z, e]
    simp only [whiskerRightIso_inv, Bicategory.comp_whiskerRight,
      Bicategory.whiskerLeft_comp, Category.assoc]
    bicategory
  let P := (G.map₂ (λ_ (η.app a)).hom ≫ (λ_ X).inv ≫ e.inv ▷ X) ▷ W
  have hLift := congrArg (fun t => P ≫ t) hSuffix
  simpa only [P, M, X, Y, I₀, I₁, W, Z, e,
    Bicategory.comp_whiskerRight, Category.assoc] using hLift

set_option backward.isDefEq.respectTransparency false in
/-- Composition preserves right unitors. -/
private theorem compMap₂RightUnitorLaw {F F' : Hom A B} {G G' : Hom B C}
    (η : F ⟶ F') (θ : G ⟶ G') :
    compMap₂ A B C (ρ_ η).hom (ρ_ θ).hom =
      (compMapComp A B C η θ (𝟙 F') (𝟙 G')).hom ≫
        compMap A B C η θ ◁ (compMapId A B C F' G').hom ≫
        (ρ_ (compMap A B C η θ)).hom := by
  dsimp only [compMap, compMap₂, StrongTrans.comp_app]
  ext a
  simp only [hcompMod_app, StrongTrans.homCategory_comp_as_app,
    StrongTrans.whiskerLeft_as_app, compMapComp_hom_app,
    compMapCompApp, compMapIdHomAppProj, StrongTrans.rightUnitor_hom_as_app,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    StrongTrans.comp_app, idAppProj,
    Bicategory.whiskerLeft_comp, Category.assoc]
  nth_rewrite 1 [G.map₂_right_unitor (η.app a)]
  simp only [Category.assoc, Pseudofunctor.mapComp_id_right_hom]
  have hId := θ.naturality_id (F'.obj a)
  bicat_rewrite using hId normalizing [StrongTrans.categoryStruct_id_app,
    StrongTrans.categoryStruct_id_naturality_inv, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc, Bicategory.whisker_exchange]
  simp only [pfWhiskerPairAppProj]
  let X := G.map (η.app a)
  let Y := θ.app (F'.obj a)
  let J := G.map (𝟙 (F'.obj a))
  let J' := G'.map (𝟙 (F'.obj a))
  let I := 𝟙 (G.obj (F'.obj a))
  let I' := 𝟙 (G'.obj (F'.obj a))
  let W := Y ≫ I'
  let Z := X ≫ Y
  let e := G.mapId (F'.obj a)
  let e' := G'.mapId (F'.obj a)
  have hSuffix :
      (((X ◁ e.hom) ≫ (ρ_ X).hom) ▷ W) ≫ (X ◁ (ρ_ Y).hom) =
        (α_ X J W).hom ≫ (X ◁ (α_ J Y I').inv) ≫
          (X ◁ (((e.hom ▷ Y) ≫ (λ_ Y).hom ≫ (ρ_ Y).inv ≫
            (Y ◁ e'.inv)) ▷ I')) ≫
          (α_ X (Y ≫ J') I').inv ≫
          (whiskerRightIso (α_ X Y J') I').inv ≫
          (α_ (X ≫ Y) J' I').hom ≫
          ((X ≫ Y) ◁ (ρ_ J').hom) ≫
          ((X ≫ Y) ◁ e'.hom) ≫ (ρ_ (X ≫ Y)).hom := by
    have hρ' := Bicategory.rightUnitor_naturality e'.hom
    have hρ'Ctx := congrArg (fun t => (Z ◁ t) ≫ (ρ_ Z).hom) hρ'
    simp only [Bicategory.whiskerLeft_comp, Category.assoc] at hρ'Ctx
    rw [← hρ'Ctx]
    simp only [whiskerRightIso_inv, Bicategory.comp_whiskerRight,
      Bicategory.whiskerLeft_comp, Category.assoc]
    bicategory
    simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom,
      Bicategory.whiskerLeft_comp, Category.assoc]
    -- The first coherence pass changes the word; this bounded second cleanup is material.
    try bicat_reassoc_exchange
    try cancel_whiskered_iso_pairs
    bicat_normalize
  let P := (G.map₂ (ρ_ (η.app a)).hom ≫ (ρ_ X).inv ≫ X ◁ e.inv) ▷ W
  have hLift := congrArg (fun t => P ≫ t) hSuffix
  simpa only [P, X, Y, J, J', I, I', W, Z, e, e',
    Bicategory.comp_whiskerRight, Category.assoc] using hLift

/-- Pseudofunctorial composition of pseudofunctors, diagrammatically
oriented: `(F, G) ↦ F.comp G` on objects, `hcomp` / `hcompMod` on cells.

The public domain remains the product `(Hom A B × Hom B C)`; this is the
complete product domain. Internal helpers take explicit per-factor
components, so only this assembly projects with `f.1` / `f.2` and
`Γ.1` / `Γ.2`, bridged by the general product projection API. -/
def comp : (Hom A B × Hom B C) ⥤ᵖ Hom A C where
  obj := compObj A B C
  map f := compMap A B C f.1 f.2
  map₂ Γ := compMap₂ A B C Γ.1 Γ.2
  mapId X := compMapId A B C X.1 X.2
  mapComp f g := compMapComp A B C f.1 f.2 g.1 g.2
  map₂_id f := by
    simpa only [Pseudofunctor.prod_id₂_fst,
      Pseudofunctor.prod_id₂_snd]
      using compMap₂IdLaw A B C f.1 f.2
  map₂_comp Γ Δ := by
    simpa only [Bicategory.Prod.vcomp_fst,
      Bicategory.Prod.vcomp_snd]
      using compMap₂CompLaw A B C Γ.1 Δ.1 Γ.2 Δ.2
  map₂_whisker_left f _ _ m := by
    simpa only [Bicategory.Prod.whiskerLeft_fst,
      Bicategory.Prod.whiskerLeft_snd]
      using compMap₂WhiskerLeftLaw A B C f.1 f.2 m.1 m.2
  map₂_whisker_right Γ h := by
    simpa only [Bicategory.Prod.whiskerRight_fst,
      Bicategory.Prod.whiskerRight_snd]
      using compMap₂WhiskerRightLaw A B C Γ.1 Γ.2 h.1 h.2
  map₂_associator f g h := by
    simpa only [Bicategory.Prod.comp_fst,
      Bicategory.Prod.comp_snd,
      Bicategory.Prod.associator_hom_fst,
      Bicategory.Prod.associator_hom_snd]
      using compMap₂AssociatorLaw A B C f.1 f.2 g.1 g.2 h.1 h.2
  map₂_left_unitor f := by
    simpa only [Bicategory.Prod.id_eq,
      Bicategory.Prod.comp_fst,
      Bicategory.Prod.comp_snd,
      Bicategory.Prod.leftUnitor_hom_fst,
      Bicategory.Prod.leftUnitor_hom_snd]
      using compMap₂LeftUnitorLaw A B C f.1 f.2
  map₂_right_unitor f := by
    simpa only [Bicategory.Prod.id_eq,
      Bicategory.Prod.comp_fst,
      Bicategory.Prod.comp_snd,
      Bicategory.Prod.rightUnitor_hom_fst,
      Bicategory.Prod.rightUnitor_hom_snd]
      using compMap₂RightUnitorLaw A B C f.1 f.2

end Comp

end CategoryTheory.Pseudofunctor.Composition
