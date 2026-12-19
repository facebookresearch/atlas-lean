/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Strictification.Functor.Composition
import MathlibExt.CategoryTheory.Bicategory.Strictification.Functor.Identity

/-!
# Strictification of weak pseudofunctors on string bicategories

The examples use the mapped-evaluation comparison of an arbitrary weak pseudofunctor,
its conjugated action on original two-cells, the strict pseudofunctor between string
bicategories, and the identity and composite comparisons. They are evaluated on explicit
empty, one-arrow and two-arrow strings and on arbitrary original two-cells, with
independent object, arrow and cell universes for the three bicategories.
-/

open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Bicategory.StrictificationHom
open Quiver

namespace MathlibExtTest.BicategoryStrictificationFunctor

universe wB vB uB wC vC uC wD vD uD

variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
  {C : Type uC} [instC : Bicategory.{wC, vC} C]
  {D : Type uD} [instD : Bicategory.{wD, vD} D]

/-! ## Mapped evaluation of explicit strings -/

/-- The empty string uses the inverse of the supplied unit. -/
example (F : B ⥤ᵖ C) (a : B) :
    mappedPathEvaluationIso F (Path.nil : Path a a) = (F.mapId a).symm :=
  mappedPathEvaluationIso_nil F a

/-- A one-arrow string uses the supplied unit, whiskered by the mapped arrow, and then
the inverse of the supplied compositor at the initial identity. -/
example (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) :
    mappedPathEvaluationIso F f.toPath =
      whiskerRightIso (F.mapId a).symm (F.map f) ≪≫ (F.mapComp (𝟙 a) f).symm :=
  mappedPathEvaluationIso_cons F Path.nil f

/-- A two-arrow string unfolds to two compositor steps after the unit step. -/
example (F : B ⥤ᵖ C) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    mappedPathEvaluationIso F (f.toPath.cons g) =
      whiskerRightIso
          (whiskerRightIso (F.mapId a).symm (F.map f) ≪≫ (F.mapComp (𝟙 a) f).symm)
          (F.map g) ≪≫
        (F.mapComp (𝟙 a ≫ f) g).symm :=
  rfl

/-- The hom functor of a mapped string sends a one-arrow string to the one-arrow string
of the mapped arrow. -/
example (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) :
    (mappedHomFunctor F a b).obj f.toPath = (F.map f).toPath :=
  mappedHomFunctor_obj F a b f.toPath

/-- An arbitrary original two-cell is conjugated by both chosen comparisons. -/
example (F : B ⥤ᵖ C) {a b : B} {p q : HomCategory a b} (η : p ⟶ q) :
    ((mappedHomFunctor F a b).map η).hom =
      (mappedPathEvaluationIso F p).hom ≫ F.map₂ η.hom ≫
        (mappedPathEvaluationIso F q).inv :=
  mappedHomFunctor_map F a b η

/-- The cell from the empty string to the singleton identity is mapped with the supplied
unit, the original inverse left unitor and the supplied compositor. -/
example (F : B ⥤ᵖ C) (a : B) :
    ((mappedHomFunctor F a a).map (emptyIdentityIso a).hom).hom =
      (F.mapId a).inv ≫ F.map₂ (λ_ (𝟙 a)).inv ≫
        (F.mapComp (𝟙 a) (𝟙 a)).hom ≫ (F.mapId a).hom ▷ F.map (𝟙 a) :=
  rfl

/-! ## Concatenation caps -/

/-- Concatenation with the empty string is the original inverse right unitor. -/
example {a b : B} (p : Path a b) :
    pathEvalConcatIso p (Path.nil : Path b b) = (ρ_ (pathEval p)).symm :=
  pathEvalConcatIso_nil p

/-- Attaching one arrow to a one-arrow suffix uses the original associator. -/
example {a b c d : B} (p : Path a b) (g : b ⟶ c) (h : c ⟶ d) :
    pathEvalConcatIso p (g.toPath.cons h) =
      whiskerRightIso (pathEvalConcatIso p g.toPath) h ≪≫ α_ (pathEval p) (𝟙 b ≫ g) h :=
  pathEvalConcatIso_cons p g.toPath h

/-- The whole comparison is compatible with concatenation of two one-arrow strings. -/
example (F : B ⥤ᵖ C) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    mappedPathEvaluationIso F (f.toPath.comp g.toPath) ≪≫
        F.map₂Iso (pathEvalConcatIso f.toPath g.toPath) ≪≫
        F.mapComp (pathEval f.toPath) (pathEval g.toPath) =
      eqToIso (congrArg (fun r : Path (F.obj a) (F.obj c) => pathEval r)
          (F.toPrefunctor.mapPath_comp f.toPath g.toPath)) ≪≫
        pathEvalConcatIso (F.toPrefunctor.mapPath f.toPath)
          (F.toPrefunctor.mapPath g.toPath) ≪≫
        whiskerRightIso (mappedPathEvaluationIso F f.toPath)
          (pathEval (F.toPrefunctor.mapPath g.toPath)) ≪≫
        whiskerLeftIso (F.map (pathEval f.toPath)) (mappedPathEvaluationIso F g.toPath) :=
  mappedPathEvaluationIso_comp F f.toPath g.toPath

/-- The inverse compatibility, with every inverse in its original order. -/
example (F : B ⥤ᵖ C) {a b c : B} (p : Path a b) (q : Path b c) :
    (F.mapComp (pathEval p) (pathEval q)).inv ≫
        F.map₂ (pathEvalConcatIso p q).inv ≫
        (mappedPathEvaluationIso F (p.comp q)).inv =
      F.map (pathEval p) ◁ (mappedPathEvaluationIso F q).inv ≫
        (mappedPathEvaluationIso F p).inv ▷ pathEval (F.toPrefunctor.mapPath q) ≫
        (pathEvalConcatIso (F.toPrefunctor.mapPath p)
          (F.toPrefunctor.mapPath q)).inv ≫
        eqToHom (congrArg (fun r : Path (F.obj a) (F.obj c) => pathEval r)
          (F.toPrefunctor.mapPath_comp p q)).symm :=
  mappedPathEvaluationIso_comp_inv F p q

/-! ## Whiskering on original two-cells -/

/-- Left whiskering by a one-arrow string is preserved on an arbitrary two-cell. -/
example (F : B ⥤ᵖ C) {a b c : B} (f : a ⟶ b) {q q' : HomCategory b c} (η : q ⟶ q') :
    (mappedHomFunctor F a c).map ((concatWhiskerLeftFunctor a b c f.toPath).map η) =
      eqToHom (C := HomCategory (F.obj a) (F.obj c))
        (F.toPrefunctor.mapPath_comp f.toPath q) ≫
      (concatWhiskerLeftFunctor (F.obj a) (F.obj b) (F.obj c)
        (F.toPrefunctor.mapPath f.toPath)).map ((mappedHomFunctor F b c).map η) ≫
      eqToHom (C := HomCategory (F.obj a) (F.obj c))
        (F.toPrefunctor.mapPath_comp f.toPath q').symm :=
  mappedHomFunctor_whisker_left F f.toPath η

/-- Right whiskering by a one-arrow string is preserved on an arbitrary two-cell. -/
example (F : B ⥤ᵖ C) {a b c : B} {p p' : HomCategory a b} (η : p ⟶ p') (g : b ⟶ c) :
    (mappedHomFunctor F a c).map ((concatWhiskerRightFunctor a b c g.toPath).map η) =
      eqToHom (C := HomCategory (F.obj a) (F.obj c))
        (F.toPrefunctor.mapPath_comp p g.toPath) ≫
      (concatWhiskerRightFunctor (F.obj a) (F.obj b) (F.obj c)
        (F.toPrefunctor.mapPath g.toPath)).map ((mappedHomFunctor F a b).map η) ≫
      eqToHom (C := HomCategory (F.obj a) (F.obj c))
        (F.toPrefunctor.mapPath_comp p' g.toPath).symm :=
  mappedHomFunctor_whisker_right F η g.toPath

/-! ## The strict pseudofunctor of string bicategories -/

/-- The strictification of an arbitrary weak pseudofunctor is a strict pseudofunctor
between the two string bicategories. -/
example (F : B ⥤ᵖ C) :
    @StrictPseudofunctor (Paths B) (@stringBicategory B instB)
      (Paths C) (@stringBicategory C instC) :=
  strictifyPseudofunctor F

/-- Objects are mapped by the original object map. -/
example (F : B ⥤ᵖ C) (a : B) :
    (strictifyPseudofunctor F).obj (a : Paths B) = (F.obj a : Paths C) :=
  strictifyPseudofunctor_obj F a

/-- A two-arrow string is mapped entry by entry. -/
example (F : B ⥤ᵖ C) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (strictifyPseudofunctor F).map (f.toPath.cons g : HomCategory a c) =
      (F.map f).toPath.cons (F.map g) :=
  rfl

/-- The empty string and the singleton identity have distinct images. -/
example (F : B ⥤ᵖ C) (a : B) :
    (strictifyPseudofunctor F).map (Path.nil : HomCategory a a) ≠
      (strictifyPseudofunctor F).map ((𝟙 a).toPath : HomCategory a a) := by
  change (Path.nil : Path (F.obj a) (F.obj a)) ≠ Path.nil.cons (F.map (𝟙 a))
  exact Path.nil_ne_cons _ _

/-- The two-cell action is the conjugated original two-cell. -/
example (F : B ⥤ᵖ C) {a b : B} {p q : HomCategory a b} (η : p ⟶ q) :
    letI : Bicategory.{wB, max uB vB} (Paths B) := @stringBicategory B instB
    letI : Bicategory.{wC, max uC vC} (Paths C) := @stringBicategory C instC
    (@evaluationFunctor C instC (F.obj a) (F.obj b)).map
      ((strictifyPseudofunctor F).map₂ (a := (a : Paths B)) (b := (b : Paths B)) η) =
      (mappedPathEvaluationIso F p).hom ≫ F.map₂ η.hom ≫
        (mappedPathEvaluationIso F q).inv :=
  strictifyPseudofunctor_map₂ F η

/-- Each hom functor is the conjugated mapped hom functor. -/
example (F : B ⥤ᵖ C) (a b : B) :
    letI : Bicategory.{wB, max uB vB} (Paths B) := @stringBicategory B instB
    letI : Bicategory.{wC, max uC vC} (Paths C) := @stringBicategory C instC
    (strictifyPseudofunctor F).mapFunctor (a : Paths B) (b : Paths B) =
      mappedHomFunctor F a b :=
  strictifyPseudofunctor_mapFunctor F a b

/-- The unit is the equality isomorphism of the mapped empty string. -/
example (F : B ⥤ᵖ C) (a : B) :
    letI : Bicategory.{wB, max uB vB} (Paths B) := @stringBicategory B instB
    letI : Bicategory.{wC, max uC vC} (Paths C) := @stringBicategory C instC
    (strictifyPseudofunctor F).mapId (a : Paths B) =
      eqToIso (C := HomCategory (F.obj a) (F.obj a)) (F.toPrefunctor.mapPath_nil a) :=
  strictifyPseudofunctor_mapId F a

/-- The compositor at two one-arrow strings is the path-map concatenation equality. -/
example (F : B ⥤ᵖ C) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    letI : Bicategory.{wB, max uB vB} (Paths B) := @stringBicategory B instB
    letI : Bicategory.{wC, max uC vC} (Paths C) := @stringBicategory C instC
    (strictifyPseudofunctor F).mapComp (f.toPath : HomCategory a b)
        (g.toPath : HomCategory b c) =
      eqToIso (C := HomCategory (F.obj a) (F.obj c))
        (F.toPrefunctor.mapPath_comp f.toPath g.toPath) :=
  strictifyPseudofunctor_mapComp F f.toPath g.toPath

/-! ## Identity and composite pseudofunctors -/

/-- For the identity pseudofunctor the comparison is the evaluated string equality. -/
example {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    mappedPathEvaluationIso (Pseudofunctor.id B) (f.toPath.cons g) =
      eqToIso (congrArg (fun q : Path a c => pathEval q)
        (Prefunctor.mapPath_id (f.toPath.cons g))) :=
  mappedPathEvaluationIso_id (f.toPath.cons g)

/-- The identity pseudofunctor keeps every original two-cell up to the string equalities. -/
example {a b : B} {p q : HomCategory a b} (η : p ⟶ q) :
    (mappedHomFunctor (Pseudofunctor.id B) a b).map η =
      eqToHom (C := HomCategory a b) (Prefunctor.mapPath_id p) ≫ η ≫
        eqToHom (C := HomCategory a b) (Prefunctor.mapPath_id q).symm :=
  mappedHomFunctor_id η

/-- The same two-cell, heterogeneously, before changing string presentations. -/
example {a b : B} {p q : HomCategory a b} (η : p ⟶ q) :
    HEq ((mappedHomFunctor (Pseudofunctor.id B) a b).map η) η :=
  mappedHomFunctor_id_heq η

/-- For a composite of weak pseudofunctors, the comparison at a one-arrow string is the two
original comparisons in their original order. -/
example (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) {a b : B} (f : a ⟶ b) :
    mappedPathEvaluationIso (F.comp G) f.toPath =
      eqToIso (congrArg (fun r : Path (G.obj (F.obj a)) (G.obj (F.obj b)) => pathEval r)
          (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor f.toPath)) ≪≫
        mappedPathEvaluationIso G (F.toPrefunctor.mapPath f.toPath) ≪≫
        G.map₂Iso (mappedPathEvaluationIso F f.toPath) :=
  mappedPathEvaluationIso_composite F G f.toPath

/-- The inverse composite comparison keeps the original inverses. -/
example (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) {a b : B} (p : Path a b) :
    (mappedPathEvaluationIso (F.comp G) p).inv =
      G.map₂ (mappedPathEvaluationIso F p).inv ≫
        (mappedPathEvaluationIso G (F.toPrefunctor.mapPath p)).inv ≫
        eqToHom (congrArg (fun r : Path (G.obj (F.obj a)) (G.obj (F.obj b)) => pathEval r)
          (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor p)).symm :=
  mappedPathEvaluationIso_composite_inv F G p

/-- The two-cell action of a composite is the composite of the two actions, up to the string
equalities of the composite path map. -/
example (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) {a b : B} {p q : HomCategory a b} (η : p ⟶ q) :
    (mappedHomFunctor (F.comp G) a b).map η =
      eqToHom (C := HomCategory (G.obj (F.obj a)) (G.obj (F.obj b)))
        (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor p) ≫
      ((mappedHomFunctor F a b) ⋙ mappedHomFunctor G (F.obj a) (F.obj b)).map η ≫
      eqToHom (C := HomCategory (G.obj (F.obj a)) (G.obj (F.obj b)))
        (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor q).symm :=
  mappedHomFunctor_composite F G η

end MathlibExtTest.BicategoryStrictificationFunctor

/-! The constructed values and their compatibility laws use only the standard axioms. -/

run_cmd Lean.Elab.Command.liftCoreM do
  let targets := #[
    ``CategoryTheory.Bicategory.StrictificationHom.mappedPathEvaluationIso,
    ``CategoryTheory.Bicategory.StrictificationHom.mappedHomFunctor,
    ``CategoryTheory.Bicategory.StrictificationHom.pathEvalConcatIso_cons,
    ``CategoryTheory.Bicategory.StrictificationHom.mappedPathEvaluationIso_comp,
    ``CategoryTheory.Bicategory.StrictificationHom.mappedHomFunctor_whisker_left,
    ``CategoryTheory.Bicategory.StrictificationHom.mappedHomFunctor_whisker_right,
    ``CategoryTheory.Bicategory.StrictificationHom.strictifyPseudofunctor,
    ``CategoryTheory.Bicategory.StrictificationHom.mappedHomFunctor_id_heq,
    ``CategoryTheory.Bicategory.StrictificationHom.mappedHomFunctor_composite]
  for target in targets do
    for ax in (← Lean.collectAxioms target) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
        throwError "string strictification: {target} uses {ax}"
