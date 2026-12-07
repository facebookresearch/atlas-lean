/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Strictification.Functor.Strict

/-!
# Composition of mapped evaluation comparisons

The actual recursive comparison for a composite pseudofunctor is the two
original comparisons, followed in their original order. The unit and
compositor are those of the actual composite pseudofunctor.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver

universe wB vB uB wC vC uC wD vD uD

private theorem comparison_conjugation
    {A : Type*} [Category A] {Z : Type*} [Category Z] (H : A ⥤ Z)
    {x y x' y' : A} (ef : x ≅ y) (eg : x' ≅ y') (η : y ⟶ y')
    {p q p' q' : Z} (cf : p ≅ q) (cg : p' ≅ q')
    (vf : q ≅ H.obj x) (vg : q' ≅ H.obj x')
    (sf : p ≅ H.obj y) (sg : p' ≅ H.obj y')
    (hf : sf = cf ≪≫ vf ≪≫ H.mapIso ef) (hg : sg = cg ≪≫ vg ≪≫ H.mapIso eg) :
    sf.hom ≫ H.map η ≫ sg.inv =
      cf.hom ≫ (vf.hom ≫ H.map (ef.hom ≫ η ≫ eg.inv) ≫ vg.inv) ≫ cg.inv := by
  rw [hf, hg]
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Functor.map_comp, Category.assoc]

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

/-- The composite path-map equality uses its actual right whisker on attaching an arrow. -/
theorem mapPath_composite_eqToHom_cons (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    {a b c : B} (p : Path a b) (f : b ⟶ c) :
    eqToHom (congrArg (fun r : Path (G.obj (F.obj a)) (G.obj (F.obj c)) => pathEval r)
      (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor (p.cons f))) =
    eqToHom (congrArg (fun r : Path (G.obj (F.obj a)) (G.obj (F.obj b)) => pathEval r)
      (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor p)) ▷ G.map (F.map f) := by
  exact pathEval_eqToHom_cons
    (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor p) (G.map (F.map f))

/-- The comparison for a composite retains both original comparisons and all weak unit data. -/
theorem mappedPathEvaluationIso_composite_hom (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    {a b : B} (p : Path a b) :
    (mappedPathEvaluationIso (F.comp G) p).hom =
      eqToHom (congrArg (fun r : Path (G.obj (F.obj a)) (G.obj (F.obj b)) => pathEval r)
          (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor p)) ≫
        (mappedPathEvaluationIso G (F.toPrefunctor.mapPath p)).hom ≫
        G.map₂ (mappedPathEvaluationIso F p).hom := by
  induction p with
  | nil =>
    change (G.mapId (F.obj a)).inv ≫ G.map₂ (F.mapId a).inv =
      𝟙 _ ≫ (G.mapId (F.obj a)).inv ≫ G.map₂ (F.mapId a).inv
    exact (Category.id_comp _).symm
  | @cons b c p f ih =>
    have hComp : (F.comp G).mapComp (pathEval p) f =
        G.map₂Iso (F.mapComp (pathEval p) f) ≪≫
          G.mapComp (F.map (pathEval p)) (F.map f) := rfl
    rw [mapPath_composite_eqToHom_cons]
    simp only [Prefunctor.mapPath_cons, pathEval_cons, mappedPathEvaluationIso_cons,
      Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    simp only [hComp]
    simp only [Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, G.map₂_comp,
      G.map₂_whisker_right, Category.assoc, Iso.inv_hom_id_assoc]
    let M : pathEval ((F.comp G).toPrefunctor.mapPath p) ⟶
        pathEval (G.toPrefunctor.mapPath (F.toPrefunctor.mapPath p)) :=
      eqToHom (congrArg
        (fun r : Path (G.obj (F.obj a)) (G.obj (F.obj b)) => pathEval r)
        (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor p))
    let N := (mappedPathEvaluationIso G (F.toPrefunctor.mapPath p)).hom
    let P := G.map₂ (mappedPathEvaluationIso F p).hom
    let z := (G.mapComp (F.map (pathEval p)) (F.map f)).inv ≫
      G.map₂ (F.mapComp (pathEval p) f).inv
    have ht := congrArg
      (fun η : pathEval ((F.comp G).toPrefunctor.mapPath p) ⟶ G.map (F.map (pathEval p)) =>
        η ▷ G.map (F.map f) ≫ z) ih
    have h1 := comp_whiskerRight_assoc M (N ≫ P) (G.map (F.map f)) z
    have h2 := congrArg
      (fun η : pathEval (G.toPrefunctor.mapPath (F.toPrefunctor.mapPath p)) ≫
          G.map (F.map f) ⟶ G.map (F.map (pathEval p ≫ f)) =>
        M ▷ G.map (F.map f) ≫ η)
      (comp_whiskerRight_assoc N P (G.map (F.map f)) z)
    exact ht.trans (h1.trans h2)

/-- Composition compatibility of the whole chosen isomorphism. -/
theorem mappedPathEvaluationIso_composite (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    {a b : B} (p : Path a b) :
    mappedPathEvaluationIso (F.comp G) p =
      eqToIso (congrArg (fun r : Path (G.obj (F.obj a)) (G.obj (F.obj b)) => pathEval r)
          (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor p)) ≪≫
        mappedPathEvaluationIso G (F.toPrefunctor.mapPath p) ≪≫
        G.map₂Iso (mappedPathEvaluationIso F p) := by
  apply Iso.ext
  exact mappedPathEvaluationIso_composite_hom F G p

/-- The same complete composite comparison retains the actual original inverses. -/
theorem mappedPathEvaluationIso_composite_inv (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    {a b : B} (p : Path a b) :
    (mappedPathEvaluationIso (F.comp G) p).inv =
      G.map₂ (mappedPathEvaluationIso F p).inv ≫
        (mappedPathEvaluationIso G (F.toPrefunctor.mapPath p)).inv ≫
        eqToHom (congrArg (fun r : Path (G.obj (F.obj a)) (G.obj (F.obj b)) => pathEval r)
          (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor p)).symm := by
  simpa only [Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, eqToIso, Category.assoc] using
    congrArg Iso.inv (mappedPathEvaluationIso_composite F G p)

/-- The complete two-cell action commutes with actual pseudofunctor composition. -/
theorem mappedHomFunctor_composite (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) {a b : B}
    {p q : HomCategory a b} (η : p ⟶ q) :
    (mappedHomFunctor (F.comp G) a b).map η =
      eqToHom (C := HomCategory (G.obj (F.obj a)) (G.obj (F.obj b)))
        (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor p) ≫
      ((mappedHomFunctor F a b) ⋙
        mappedHomFunctor G (F.obj a) (F.obj b)).map η ≫
      eqToHom (C := HomCategory (G.obj (F.obj a)) (G.obj (F.obj b)))
        (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor q).symm := by
  let cp := (@evaluationFunctor D _ (G.obj (F.obj a)) (G.obj (F.obj b))).mapIso
    (eqToIso (C := HomCategory (G.obj (F.obj a)) (G.obj (F.obj b)))
      (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor p))
  let cq := (@evaluationFunctor D _ (G.obj (F.obj a)) (G.obj (F.obj b))).mapIso
    (eqToIso (C := HomCategory (G.obj (F.obj a)) (G.obj (F.obj b)))
      (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor q))
  have hcp : cp = eqToIso (congrArg
      (fun r : Path (G.obj (F.obj a)) (G.obj (F.obj b)) => pathEval r)
      (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor p)) :=
    Iso.ext (homCategory_eqToHom_hom _)
  have hcq : cq = eqToIso (congrArg
      (fun r : Path (G.obj (F.obj a)) (G.obj (F.obj b)) => pathEval r)
      (F.toPrefunctor.mapPath_comp_apply G.toPrefunctor q)) :=
    Iso.ext (homCategory_eqToHom_hom _)
  have hp := (mappedPathEvaluationIso_composite F G p).trans
    (congrArg (fun e => e ≪≫ mappedPathEvaluationIso G (F.toPrefunctor.mapPath p) ≪≫
      G.map₂Iso (mappedPathEvaluationIso F p)) hcp.symm)
  have hq := (mappedPathEvaluationIso_composite F G q).trans
    (congrArg (fun e => e ≪≫ mappedPathEvaluationIso G (F.toPrefunctor.mapPath q) ≪≫
      G.map₂Iso (mappedPathEvaluationIso F q)) hcq.symm)
  apply InducedCategory.hom_ext
  exact comparison_conjugation (G.mapFunctor (F.obj a) (F.obj b))
    (mappedPathEvaluationIso F p) (mappedPathEvaluationIso F q) (F.map₂ η.hom) cp cq
    (mappedPathEvaluationIso G (F.toPrefunctor.mapPath p))
    (mappedPathEvaluationIso G (F.toPrefunctor.mapPath q))
    (mappedPathEvaluationIso (F.comp G) p) (mappedPathEvaluationIso (F.comp G) q) hp hq

end CategoryTheory.Bicategory.StrictificationHom
