/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Strictification.Evaluation
public import MathlibExt.CategoryTheory.Bicategory.Strictification.Functor.Compatibility

/-!
# Whiskering of mapped strings

The conjugated action on arbitrary original two-cells preserves both string
whiskerings. The maps of concatenated words are identified by their actual
path-map equality, while the proof uses the derived cap compatibility.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver

universe wB vB uB wC vC uC

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- Left whiskering is preserved on all original two-cells. -/
theorem mappedHomFunctor_whisker_left (F : B ⥤ᵖ C) {a b c : B}
    (p : HomCategory a b) {q q' : HomCategory b c} (η : q ⟶ q') :
    (mappedHomFunctor F a c).map ((concatWhiskerLeftFunctor a b c p).map η) =
      eqToHom (C := HomCategory (F.obj a) (F.obj c))
        (F.toPrefunctor.mapPath_comp p q) ≫
      (concatWhiskerLeftFunctor (F.obj a) (F.obj b) (F.obj c)
        (F.toPrefunctor.mapPath p)).map ((mappedHomFunctor F b c).map η) ≫
      eqToHom (C := HomCategory (F.obj a) (F.obj c))
        (F.toPrefunctor.mapPath_comp p q').symm := by
  apply InducedCategory.hom_ext
  let ηB : pathEval (p.comp q) ⟶ pathEval (p.comp q') :=
    ((concatWhiskerLeftFunctor a b c p).map η).hom
  let ηC : pathEval ((F.toPrefunctor.mapPath p).comp (F.toPrefunctor.mapPath q)) ⟶
      pathEval ((F.toPrefunctor.mapPath p).comp (F.toPrefunctor.mapPath q')) :=
    ((concatWhiskerLeftFunctor (F.obj a) (F.obj b) (F.obj c)
      (F.toPrefunctor.mapPath p)).map ((mappedHomFunctor F b c).map η)).hom
  have hB : ηB =
      (pathEvalConcatIso p q).hom ≫ pathEval p ◁ η.hom ≫
      (pathEvalConcatIso p q').inv := evaluation_whisker_left a b c p η
  have hC : ηC =
      (pathEvalConcatIso (F.toPrefunctor.mapPath p)
        (F.toPrefunctor.mapPath q)).hom ≫
      pathEval (F.toPrefunctor.mapPath p) ◁
        ((mappedPathEvaluationIso F q).hom ≫ F.map₂ η.hom ≫
          (mappedPathEvaluationIso F q').inv) ≫
      (pathEvalConcatIso (F.toPrefunctor.mapPath p)
        (F.toPrefunctor.mapPath q')).inv :=
    evaluation_whisker_left (F.obj a) (F.obj b) (F.obj c)
      (F.toPrefunctor.mapPath p) ((mappedHomFunctor F b c).map η)
  change (mappedPathEvaluationIso F (p.comp q)).hom ≫
      F.map₂ ηB ≫ (mappedPathEvaluationIso F (p.comp q')).inv =
    (eqToHom (C := HomCategory (F.obj a) (F.obj c))
      (F.toPrefunctor.mapPath_comp p q)).hom ≫ ηC ≫
    (eqToHom (C := HomCategory (F.obj a) (F.obj c))
      (F.toPrefunctor.mapPath_comp p q').symm).hom
  simp only [homCategory_eqToHom_hom]
  rw [hB, hC]
  simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, Category.assoc]
  rw [mappedPathEvaluationIso_comp_hom_assoc, mappedPathEvaluationIso_comp_inv]
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc,
    whisker_exchange_assoc]
  simp only [hom_inv_whiskerRight_assoc]

/-- Right whiskering is preserved on all original two-cells. -/
theorem mappedHomFunctor_whisker_right (F : B ⥤ᵖ C) {a b c : B}
    {p p' : HomCategory a b} (η : p ⟶ p') (q : HomCategory b c) :
    (mappedHomFunctor F a c).map ((concatWhiskerRightFunctor a b c q).map η) =
      eqToHom (C := HomCategory (F.obj a) (F.obj c))
        (F.toPrefunctor.mapPath_comp p q) ≫
      (concatWhiskerRightFunctor (F.obj a) (F.obj b) (F.obj c)
        (F.toPrefunctor.mapPath q)).map ((mappedHomFunctor F a b).map η) ≫
      eqToHom (C := HomCategory (F.obj a) (F.obj c))
        (F.toPrefunctor.mapPath_comp p' q).symm := by
  apply InducedCategory.hom_ext
  let ηB : pathEval (p.comp q) ⟶ pathEval (p'.comp q) :=
    ((concatWhiskerRightFunctor a b c q).map η).hom
  let ηC : pathEval ((F.toPrefunctor.mapPath p).comp (F.toPrefunctor.mapPath q)) ⟶
      pathEval ((F.toPrefunctor.mapPath p').comp (F.toPrefunctor.mapPath q)) :=
    ((concatWhiskerRightFunctor (F.obj a) (F.obj b) (F.obj c)
      (F.toPrefunctor.mapPath q)).map ((mappedHomFunctor F a b).map η)).hom
  have hB : ηB =
      (pathEvalConcatIso p q).hom ≫ η.hom ▷ pathEval q ≫
      (pathEvalConcatIso p' q).inv := evaluation_whisker_right a b c η q
  have hC : ηC =
      (pathEvalConcatIso (F.toPrefunctor.mapPath p)
        (F.toPrefunctor.mapPath q)).hom ≫
      ((mappedPathEvaluationIso F p).hom ≫ F.map₂ η.hom ≫
        (mappedPathEvaluationIso F p').inv) ▷ pathEval (F.toPrefunctor.mapPath q) ≫
      (pathEvalConcatIso (F.toPrefunctor.mapPath p')
        (F.toPrefunctor.mapPath q)).inv :=
    evaluation_whisker_right (F.obj a) (F.obj b) (F.obj c)
      ((mappedHomFunctor F a b).map η) (F.toPrefunctor.mapPath q)
  change (mappedPathEvaluationIso F (p.comp q)).hom ≫
      F.map₂ ηB ≫ (mappedPathEvaluationIso F (p'.comp q)).inv =
    (eqToHom (C := HomCategory (F.obj a) (F.obj c))
      (F.toPrefunctor.mapPath_comp p q)).hom ≫ ηC ≫
    (eqToHom (C := HomCategory (F.obj a) (F.obj c))
      (F.toPrefunctor.mapPath_comp p' q).symm).hom
  simp only [homCategory_eqToHom_hom]
  rw [hB, hC]
  simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_right, Category.assoc]
  rw [mappedPathEvaluationIso_comp_hom_assoc, mappedPathEvaluationIso_comp_inv]
  rw [whisker_exchange_assoc]
  simp only [whiskerLeft_hom_inv_assoc, comp_whiskerRight, Category.assoc]

end CategoryTheory.Bicategory.StrictificationHom
