/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEMAugmentationIso

/-! # A single bar augmentation component detects an invertible action -/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

private theorem emLastFace_splitEpi (A : T.Algebra) (n : ℕ) :
    IsSplitEpi (T.forget.map ((emEvaluatedAugmented A).left.δ (Fin.last (n + 1)))) := by
  rw [emEvaluatedAugmented_left]
  change IsSplitEpi (T.forget.map (emEvalAlgebra.map
    ((emBar A).map (SimplexCategory.δ (Fin.last (n + 1))).op)))
  rw [emBar_map_δ_op]
  change IsSplitEpi ((barFaceApp (T := T) (R := emRightModule) (L := algebraLeftModule A) n
    (Fin.last (n + 1)) ⟨PUnit.unit⟩).f)
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app, emRightModule_functor_map_f]
  let F := monadPow T n ⋙ T.toFunctor
  change IsSplitEpi (F.map A.a)
  apply IsSplitEpi.mk'
  refine ⟨F.map (T.η.app A.A), ?_⟩
  rw [← F.map_comp, A.unit, F.map_id]

private theorem emAction_isIso_of_carrier_augmentation (A : T.Algebra) (n : ℕ) :
    IsIso (T.forget.map ((emEvaluatedAugmented A).hom.app (op (SimplexCategory.mk n)))) →
      IsIso A.a := by
  intro hi
  induction n with
  | zero =>
    have h : T.forget.map (emAugmentationAtZero A) = A.a :=
      (SimplicialObject.Augmented.whiskeringObj_obj_hom_app_mk
        T.forget (emEvaluatedAugmented A) 0).symm.trans (emLiteralAugmented_hom_zero A)
    exact h ▸ hi
  | succ n ih =>
    let X := emEvaluatedAugmented A
    let i := Fin.last (n + 1)
    let face := T.forget.map (X.left.δ i)
    let ε := T.forget.map (X.hom.app (op (SimplexCategory.mk n)))
    have h : face ≫ ε = T.forget.map (X.hom.app (op (SimplexCategory.mk (n + 1)))) := by
      have hn := X.hom.naturality (SimplexCategory.δ i).op
      change X.left.δ i ≫ X.hom.app (op (SimplexCategory.mk n)) =
        X.hom.app (op (SimplexCategory.mk (n + 1))) ≫ 𝟙 X.right at hn
      exact (T.forget.map_comp _ _).symm.trans
        (congrArg T.forget.map (hn.trans (Category.comp_id _)))
    let : IsIso (face ≫ ε) := h.symm ▸ hi
    let : Mono face := mono_of_mono_fac (rfl : face ≫ ε = face ≫ ε)
    let : IsSplitEpi face := emLastFace_splitEpi A n
    let : IsIso face := isIso_of_mono_of_isSplitEpi face
    exact ih ((isIso_comp_left_iff face ε).mp inferInstance)

/-- Invertibility of any component of the original evaluated bar augmentation detects
invertibility of the algebra action, and conversely. For detection, each preceding
degree is recovered by cancelling a split epimorphism on carriers. -/
theorem emEvaluatedAugmented_app_isIso_iff (A : T.Algebra) (Δ : SimplexCategoryᵒᵖ) :
    IsIso ((emEvaluatedAugmented A).hom.app Δ) ↔ IsIso A.a := by
  constructor
  · intro h
    induction Δ using Opposite.rec with | op Δ => ?_
    induction Δ using SimplexCategory.rec with | _ n => ?_
    let ε := (emEvaluatedAugmented A).hom.app (op (SimplexCategory.mk n))
    let : IsIso ε := h
    exact emAction_isIso_of_carrier_augmentation A n (T.forget.mapIso (asIso ε)).isIso_hom
  · intro h
    let : IsIso A.a := h
    have hi := emEvaluatedAugmented_hom_isIso A
    exact (Iso.app (@asIso (SimplicialObject T.Algebra) _ _ _
      (emEvaluatedAugmented A).hom hi) Δ).isIso_hom

end CategoryTheory.Monad
