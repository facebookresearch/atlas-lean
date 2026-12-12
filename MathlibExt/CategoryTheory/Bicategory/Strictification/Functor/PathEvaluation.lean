/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Strictification.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Evaluation of a mapped string

For an arbitrary pseudofunctor, the comparison between evaluation of its
mapped string and the image of the original evaluation retains the actual
unit and composition isomorphisms. The native string evaluation includes an
initial identity, so the empty-string case uses the given unit comparison.

This is the comparison used in Gurski, *An algebraic theory of tricategories*,
Section 2.4.3, with the existing native evaluation convention.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver

universe wB vB uB wC vC uC

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- The whole comparison uses the original pseudofunctor unit and compositors. -/
def mappedPathEvaluationIso (F : B ⥤ᵖ C) {a : B} :
    ∀ {b : B} (p : Path a b),
      pathEval (F.toPrefunctor.mapPath p) ≅ F.map (pathEval p)
  | _, Path.nil => (F.mapId a).symm
  | _, Path.cons p f =>
      whiskerRightIso (mappedPathEvaluationIso F p) (F.map f) ≪≫
        (F.mapComp (pathEval p) f).symm

/-- Empty strings use exactly the supplied weak unit isomorphism. -/
@[simp] theorem mappedPathEvaluationIso_nil (F : B ⥤ᵖ C) (a : B) :
    mappedPathEvaluationIso F (Path.nil : Path a a) = (F.mapId a).symm := rfl

/-- Extending a string uses exactly its supplied compositor. -/
@[simp] theorem mappedPathEvaluationIso_cons (F : B ⥤ᵖ C) {a b c : B}
    (p : Path a b) (f : b ⟶ c) :
    mappedPathEvaluationIso F (p.cons f) =
      whiskerRightIso (mappedPathEvaluationIso F p) (F.map f) ≪≫
        (F.mapComp (pathEval p) f).symm := rfl

/-- The induced action on a hom-category keeps every original two-cell. -/
def mappedHomFunctor (F : B ⥤ᵖ C) (a b : B) :
    HomCategory a b ⥤ HomCategory (F.obj a) (F.obj b) where
  obj p := F.toPrefunctor.mapPath p
  map {p q} η := InducedCategory.homMk
    ((mappedPathEvaluationIso F p).hom ≫ F.map₂ η.hom ≫
      (mappedPathEvaluationIso F q).inv)
  map_id p := by
    apply InducedCategory.hom_ext
    change (mappedPathEvaluationIso F p).hom ≫ F.map₂ (𝟙 (pathEval p)) ≫
      (mappedPathEvaluationIso F p).inv = 𝟙 _
    simp only [PrelaxFunctor.map₂_id, Category.id_comp, Iso.hom_inv_id]
  map_comp {p q r} η θ := by
    apply InducedCategory.hom_ext
    change (mappedPathEvaluationIso F p).hom ≫ F.map₂ (η.hom ≫ θ.hom) ≫
      (mappedPathEvaluationIso F r).inv =
      ((mappedPathEvaluationIso F p).hom ≫ F.map₂ η.hom ≫
        (mappedPathEvaluationIso F q).inv) ≫
      ((mappedPathEvaluationIso F q).hom ≫ F.map₂ θ.hom ≫
        (mappedPathEvaluationIso F r).inv)
    simp only [PrelaxFunctor.map₂_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- The object action maps each original arrow of the word. -/
@[simp] theorem mappedHomFunctor_obj (F : B ⥤ᵖ C) (a b : B) (p : HomCategory a b) :
    (mappedHomFunctor F a b).obj p = F.toPrefunctor.mapPath p := rfl

/-- The complete two-cell action is the conjugated original map, with both chosen comparisons. -/
@[simp] theorem mappedHomFunctor_map (F : B ⥤ᵖ C) (a b : B)
    {p q : HomCategory a b} (η : p ⟶ q) :
    ((mappedHomFunctor F a b).map η).hom =
      (mappedPathEvaluationIso F p).hom ≫ F.map₂ η.hom ≫
        (mappedPathEvaluationIso F q).inv := rfl

end CategoryTheory.Bicategory.StrictificationHom
