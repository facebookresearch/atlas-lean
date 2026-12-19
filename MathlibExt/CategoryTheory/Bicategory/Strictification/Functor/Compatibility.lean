/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Strictification.Functor.Concatenation

/-!
# Mapped string evaluation and concatenation

The recursively chosen comparison respects the original structural caps for
every weak pseudofunctor. Both the original unit and compositor occur in the
result; equality of mapped words supplies only the change of presentation.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver

universe wB vB uB wC vC uC

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- Evaluation of an equality between extended words is its right whisker. -/
theorem pathEval_eqToHom_cons {a b c : C} {p q : Path a b}
    (h : p = q) (f : b ⟶ c) :
    eqToHom (congrArg (fun r : Path a b => pathEval (r.cons f)) h) =
      eqToHom (congrArg (fun r : Path a b => pathEval r) h) ▷ f := by
  cases h
  exact (id_whiskerRight _ _).symm

/-- The path-map concatenation equality, evaluated on attaching the last arrow. -/
theorem mapPath_comp_eqToHom_cons (F : B ⥤ᵖ C) {a b c d : B}
    (p : Path a b) (q : Path b c) (f : c ⟶ d) :
    eqToHom (congrArg (fun r : Path (F.obj a) (F.obj d) => pathEval r)
      (F.toPrefunctor.mapPath_comp p (q.cons f))) =
    eqToHom (congrArg (fun r : Path (F.obj a) (F.obj c) => pathEval r)
      (F.toPrefunctor.mapPath_comp p q)) ▷ F.map f := by
  exact pathEval_eqToHom_cons (F.toPrefunctor.mapPath_comp p q) (F.map f)

/-- The empty suffix uses the supplied weak unit and the original right unitor. -/
theorem mappedPathEvaluationIso_comp_nil (F : B ⥤ᵖ C) {a b : B}
    (p : Path a b) :
    (mappedPathEvaluationIso F p).hom ≫
        F.map₂ (pathEvalConcatIso p (Path.nil : Path b b)).hom ≫
        (F.mapComp (pathEval p) (𝟙 b)).hom =
      (pathEvalConcatIso (F.toPrefunctor.mapPath p)
        (Path.nil : Path (F.obj b) (F.obj b))).hom ≫
        (mappedPathEvaluationIso F p).hom ▷ 𝟙 (F.obj b) ≫
        F.map (pathEval p) ◁ (F.mapId b).inv := by
  rw [pathEvalConcatIso_nil, pathEvalConcatIso_nil]
  change (mappedPathEvaluationIso F p).hom ≫
      F.map₂ (ρ_ (pathEval p)).inv ≫ (F.mapComp (pathEval p) (𝟙 b)).hom =
    (ρ_ (pathEval (F.toPrefunctor.mapPath p))).inv ≫
      (mappedPathEvaluationIso F p).hom ▷ 𝟙 (F.obj b) ≫
      F.map (pathEval p) ◁ (F.mapId b).inv
  rw [F.mapComp_id_right_hom]
  rw [← F.map₂_comp_assoc, Iso.inv_hom_id, F.map₂_id, Category.id_comp]
  exact rightUnitor_inv_naturality_assoc (mappedPathEvaluationIso F p).hom _

/-- Compatibility of the whole mapped evaluation with concatenation of words.
The comparison uses the given original cap, unit and compositor without
assuming a preservation square as an additional hypothesis. -/
@[reassoc] theorem mappedPathEvaluationIso_comp_hom (F : B ⥤ᵖ C) {a b c : B}
    (p : Path a b) (q : Path b c) :
    (mappedPathEvaluationIso F (p.comp q)).hom ≫
        F.map₂ (pathEvalConcatIso p q).hom ≫
        (F.mapComp (pathEval p) (pathEval q)).hom =
      eqToHom (congrArg (fun r : Path (F.obj a) (F.obj c) => pathEval r)
          (F.toPrefunctor.mapPath_comp p q)) ≫
        (pathEvalConcatIso (F.toPrefunctor.mapPath p)
          (F.toPrefunctor.mapPath q)).hom ≫
        (mappedPathEvaluationIso F p).hom ▷ pathEval (F.toPrefunctor.mapPath q) ≫
        F.map (pathEval p) ◁ (mappedPathEvaluationIso F q).hom := by
  induction q with
  | nil =>
    change (mappedPathEvaluationIso F p).hom ≫
        F.map₂ (pathEvalConcatIso p (Path.nil : Path b b)).hom ≫
        (F.mapComp (pathEval p) (𝟙 b)).hom =
      𝟙 (pathEval (F.toPrefunctor.mapPath p)) ≫
        (pathEvalConcatIso (F.toPrefunctor.mapPath p)
          (Path.nil : Path (F.obj b) (F.obj b))).hom ≫
        (mappedPathEvaluationIso F p).hom ▷ 𝟙 (F.obj b) ≫
        F.map (pathEval p) ◁ (F.mapId b).inv
    rw [Category.id_comp]
    exact mappedPathEvaluationIso_comp_nil F p
  | @cons c d q f ih =>
    rw [mapPath_comp_eqToHom_cons]
    simp only [Path.comp_cons, Prefunctor.mapPath_cons, pathEval_cons,
      mappedPathEvaluationIso_cons, pathEvalConcatIso_cons, Iso.trans_hom,
      Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂_comp,
      F.map₂_whisker_right, F.map₂_associator, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, ih]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
      associator_naturality_middle_assoc, associator_naturality_left_assoc,
      Iso.inv_hom_id, Category.comp_id]

/-- The same compatibility for the entire chosen isomorphism. -/
theorem mappedPathEvaluationIso_comp (F : B ⥤ᵖ C) {a b c : B}
    (p : Path a b) (q : Path b c) :
    mappedPathEvaluationIso F (p.comp q) ≪≫
        F.map₂Iso (pathEvalConcatIso p q) ≪≫
        F.mapComp (pathEval p) (pathEval q) =
      eqToIso (congrArg (fun r : Path (F.obj a) (F.obj c) => pathEval r)
          (F.toPrefunctor.mapPath_comp p q)) ≪≫
        pathEvalConcatIso (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q) ≪≫
        whiskerRightIso (mappedPathEvaluationIso F p)
          (pathEval (F.toPrefunctor.mapPath q)) ≪≫
        whiskerLeftIso (F.map (pathEval p)) (mappedPathEvaluationIso F q) := by
  apply Iso.ext
  exact mappedPathEvaluationIso_comp_hom F p q

/-- Inverse compatibility retains every chosen inverse in its original order. -/
@[reassoc] theorem mappedPathEvaluationIso_comp_inv (F : B ⥤ᵖ C) {a b c : B}
    (p : Path a b) (q : Path b c) :
    (F.mapComp (pathEval p) (pathEval q)).inv ≫
        F.map₂ (pathEvalConcatIso p q).inv ≫
        (mappedPathEvaluationIso F (p.comp q)).inv =
      F.map (pathEval p) ◁ (mappedPathEvaluationIso F q).inv ≫
        (mappedPathEvaluationIso F p).inv ▷ pathEval (F.toPrefunctor.mapPath q) ≫
        (pathEvalConcatIso (F.toPrefunctor.mapPath p)
          (F.toPrefunctor.mapPath q)).inv ≫
        eqToHom (congrArg (fun r : Path (F.obj a) (F.obj c) => pathEval r)
          (F.toPrefunctor.mapPath_comp p q)).symm := by
  simpa only [Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, eqToIso, Category.assoc] using
    congrArg Iso.inv (mappedPathEvaluationIso_comp F p q)

/-- Equality-induced cells in a word hom-category evaluate to the same equality. -/
theorem homCategory_eqToHom_hom {a b : C} {p q : HomCategory a b} (h : p = q) :
    (eqToHom (C := HomCategory a b) h).hom =
      eqToHom (congrArg (fun r : Path a b => pathEval r) h) := by
  cases h
  rfl

end CategoryTheory.Bicategory.StrictificationHom
