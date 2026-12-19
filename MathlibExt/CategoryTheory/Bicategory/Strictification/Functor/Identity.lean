/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Strictification.Functor.Compatibility

/-! The actual identity pseudofunctor retains every original word and two-cell. -/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver

universe w v u

variable {B : Type u} [instB : Bicategory.{w, v} B]

/-- The comparison for the identity functor is the actual word equality cell. -/
theorem mappedPathEvaluationIso_id_hom {a b : B} (p : Path a b) :
    (mappedPathEvaluationIso (Pseudofunctor.id B) p).hom =
      eqToHom (congrArg (fun q : Path a b => pathEval q) (Prefunctor.mapPath_id p)) := by
  induction p with
  | nil => rfl
  | @cons b c p f ih =>
    change (mappedPathEvaluationIso (Pseudofunctor.id B) p).hom ▷ f ≫ 𝟙 _ = _
    exact (Category.comp_id _).trans
      ((congrArg
        (fun η : pathEval ((Prefunctor.id B).mapPath p) ⟶ pathEval p => η ▷ f) ih).trans
        (pathEval_eqToHom_cons (Prefunctor.mapPath_id p) f).symm)

/-- The whole chosen identity comparison is precisely the evaluated word equality. -/
theorem mappedPathEvaluationIso_id {a b : B} (p : Path a b) :
    mappedPathEvaluationIso (Pseudofunctor.id B) p =
      eqToIso (congrArg (fun q : Path a b => pathEval q) (Prefunctor.mapPath_id p)) := by
  apply Iso.ext
  exact mappedPathEvaluationIso_id_hom p

/-- The complete identity action keeps all original two-cells. -/
theorem mappedHomFunctor_id {a b : B} {p q : HomCategory a b} (η : p ⟶ q) :
    (mappedHomFunctor (Pseudofunctor.id B) a b).map η =
      eqToHom (C := HomCategory a b) (Prefunctor.mapPath_id p) ≫ η ≫
        eqToHom (C := HomCategory a b) (Prefunctor.mapPath_id q).symm := by
  let cp := (@evaluationFunctor B instB a b).mapIso
    (eqToIso (C := HomCategory a b) (Prefunctor.mapPath_id p))
  let cq := (@evaluationFunctor B instB a b).mapIso
    (eqToIso (C := HomCategory a b) (Prefunctor.mapPath_id q))
  have hcp : cp = eqToIso
      (congrArg (fun t : Path a b => pathEval t) (Prefunctor.mapPath_id p)) :=
    Iso.ext (homCategory_eqToHom_hom _)
  have hcq : cq = eqToIso
      (congrArg (fun t : Path a b => pathEval t) (Prefunctor.mapPath_id q)) :=
    Iso.ext (homCategory_eqToHom_hom _)
  have hp := (mappedPathEvaluationIso_id p).trans hcp.symm
  have hq := (mappedPathEvaluationIso_id q).trans hcq.symm
  apply InducedCategory.hom_ext
  exact congrArg₂
    (fun (e : pathEval ((Prefunctor.id B).mapPath p) ≅ pathEval p)
      (f : pathEval ((Prefunctor.id B).mapPath q) ≅ pathEval q) =>
        e.hom ≫ η.hom ≫ f.inv) hp hq

/-- The same identity action is heterogeneously equal before changing word presentations. -/
theorem mappedHomFunctor_id_heq {a b : B} {p q : HomCategory a b} (η : p ⟶ q) :
    HEq ((mappedHomFunctor (Pseudofunctor.id B) a b).map η) η := by
  let H : Category.{w} (HomCategory a b) :=
    (inferInstance : Category.{w} (InducedCategory (a ⟶ b)
      (pathEval (B := B) (a := a) (b := b))))
  exact (@conj_eqToHom_iff_heq (HomCategory a b) H
    ((Prefunctor.id B).mapPath p) ((Prefunctor.id B).mapPath q) p q
    ((mappedHomFunctor (Pseudofunctor.id B) a b).map η) η
    (Prefunctor.mapPath_id p) (Prefunctor.mapPath_id q)).1 (mappedHomFunctor_id η)

end CategoryTheory.Bicategory.StrictificationHom
