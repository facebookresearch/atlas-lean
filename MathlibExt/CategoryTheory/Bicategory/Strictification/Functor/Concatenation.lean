/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Strictification.Functor.PathEvaluation

/-! Recursion of the existing structural concatenation isomorphism. -/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver

universe w v u

variable {B : Type u} [instB : Bicategory.{w, v} B]

/-- The empty right string has the original inverse right-unitor comparison. -/
theorem pathEvalConcatIso_nil {a b : B} (p : Path a b) :
    pathEvalConcatIso p (Path.nil : Path b b) = (ρ_ (pathEval p)).symm := by
  apply Iso.ext
  change (ρ_ (pathEval p)).inv ≫ 𝟙 _ = (ρ_ (pathEval p)).inv
  exact Category.comp_id _

/-- The last arrow is attached using the given original bicategory associator. -/
theorem pathEvalConcatIso_cons {a b c d : B}
    (p : Path a b) (q : Path b c) (f : c ⟶ d) :
    pathEvalConcatIso p (q.cons f) =
      whiskerRightIso (pathEvalConcatIso p q) f ≪≫
        α_ (pathEval p) (pathEval q) f := by
  let L : FreeBicategory B ⥤ᵖ B := FreeBicategory.lift (Prefunctor.id B)
  let I := FreeBicategory.inclusionMapCompAux p q
  have hWhisker : L.map₂Iso (whiskerRightIso I (FreeBicategory.Hom.of f)) =
      whiskerRightIso (L.map₂Iso I) f := by
    apply Iso.ext
    change L.map₂ (I.hom ▷ FreeBicategory.Hom.of f) = L.map₂ I.hom ▷ f
    have h := L.map₂_whisker_right I.hom (FreeBicategory.Hom.of f)
    change L.map₂ (I.hom ▷ FreeBicategory.Hom.of f) =
      𝟙 _ ≫ L.map₂ I.hom ▷ f ≫ 𝟙 _ at h
    simpa only [Category.id_comp, Category.comp_id] using h
  have hAssoc :
      L.map₂Iso (α_ (FreeBicategory.inclusionPathAux p)
        (FreeBicategory.inclusionPathAux q) (FreeBicategory.Hom.of f)) =
      α_ (pathEval p) (pathEval q) f := by
    apply Iso.ext
    rfl
  have hCap : pathEvalConcatIso p q = L.map₂Iso I := by
    change L.map₂Iso I ≪≫ Iso.refl _ = L.map₂Iso I
    exact Iso.trans_refl _
  let : Category.{max u v}
      (@FreeBicategory.Hom B instB.toCategoryStruct.toQuiver a d) :=
    @FreeBicategory.homCategory B instB.toCategoryStruct.toQuiver a d
  let U := @Bicategory.associator (FreeBicategory B)
    (@FreeBicategory.bicategory B instB.toCategoryStruct.toQuiver) a b c d
    (FreeBicategory.inclusionPathAux p) (FreeBicategory.inclusionPathAux q)
    (FreeBicategory.Hom.of f)
  let T := whiskerRightIso I (FreeBicategory.Hom.of f)
  have hCapCons : pathEvalConcatIso p (q.cons f) =
      (L.mapFunctor (a : FreeBicategory B) (d : FreeBicategory B)).mapIso
        (T ≪≫ U) := by
    change (L.mapFunctor (a : FreeBicategory B) (d : FreeBicategory B)).mapIso
      (T ≪≫ U) ≪≫ Iso.refl _ = _
    exact Iso.trans_refl _
  have hParts := congrArg₂
    (fun (J : pathEval (p.comp q) ≫ f ≅ (pathEval p ≫ pathEval q) ≫ f)
      (K : (pathEval p ≫ pathEval q) ≫ f ≅ pathEval p ≫ (pathEval q ≫ f)) => J ≪≫ K)
    hWhisker hAssoc
  have hFinal := congrArg
    (fun (J : pathEval (p.comp q) ≅ pathEval p ≫ pathEval q) =>
      whiskerRightIso J f ≪≫ α_ (pathEval p) (pathEval q) f) hCap.symm
  exact hCapCons.trans
    ((Functor.mapIso_trans
      (L.mapFunctor (a : FreeBicategory B) (d : FreeBicategory B)) T U).trans
      (hParts.trans hFinal))

end CategoryTheory.Bicategory.StrictificationHom
