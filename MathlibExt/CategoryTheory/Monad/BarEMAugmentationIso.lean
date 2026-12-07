/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEMAugmentationSectionLift

/-!
# The evaluated Eilenberg–Moore bar for an invertible action

For an algebra with invertible action, the original augmentation identifies the evaluated
bar with the constant simplicial algebra at its target. All components are the native
augmentation maps.
-/

public noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

private theorem emEvaluated_lastFace_isIso (A : T.Algebra) [IsIso A.a] (n : ℕ) :
    IsIso ((emEvaluatedAugmented A).left.δ (Fin.last (n + 1))) := by
  rw [emEvaluatedAugmented_left]
  change IsIso (emEvalAlgebra.map ((emBar A).map (SimplexCategory.δ (Fin.last (n + 1))).op))
  rw [emBar_map_δ_op]
  change IsIso (barFaceApp (T := T) (R := emRightModule) (L := algebraLeftModule A) n
    (Fin.last (n + 1)) ⟨PUnit.unit⟩)
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app]
  exact ((emRightModule (T := T)).functor.mapIso ((monadPow T n).mapIso (asIso A.a))).isIso_hom

private theorem emEvaluated_augmentation_degree_isIso (A : T.Algebra) [IsIso A.a] (n : ℕ) :
    IsIso ((emEvaluatedAugmented A).hom.app (op (SimplexCategory.mk n))) := by
  induction n with
  | zero =>
    let ε := emAugmentationAtZero A
    have h : T.forget.map ε = A.a :=
      (SimplicialObject.Augmented.whiskeringObj_obj_hom_app_mk
        T.forget (emEvaluatedAugmented A) 0).symm.trans (emLiteralAugmented_hom_zero A)
    let : IsIso (T.forget.map ε) := h.symm ▸ inferInstanceAs (IsIso A.a)
    exact isIso_of_reflects_iso ε T.forget
  | succ n ih =>
    let X := emEvaluatedAugmented A
    let i := Fin.last (n + 1)
    have h : X.left.δ i ≫ X.hom.app (op (SimplexCategory.mk n)) =
        X.hom.app (op (SimplexCategory.mk (n + 1))) := by
      have hn := X.hom.naturality (SimplexCategory.δ i).op
      change X.left.δ i ≫ X.hom.app (op (SimplexCategory.mk n)) =
        X.hom.app (op (SimplexCategory.mk (n + 1))) ≫ 𝟙 X.right at hn
      exact hn.trans (Category.comp_id _)
    let : IsIso (X.left.δ i) := emEvaluated_lastFace_isIso A n
    exact h ▸ IsIso.comp_isIso' (inferInstanceAs (IsIso (X.left.δ i))) ih

/-- The original augmentation is invertible as a natural transformation for an invertible
algebra action. -/
theorem emEvaluatedAugmented_hom_isIso (A : T.Algebra) [IsIso A.a] :
    IsIso (emEvaluatedAugmented A).hom := by
  let : ∀ Δ : SimplexCategoryᵒᵖ, IsIso ((emEvaluatedAugmented A).hom.app Δ) := by
    intro Δ
    induction Δ using Opposite.rec with | op Δ => ?_
    induction Δ using SimplexCategory.rec with | _ n => ?_
    exact emEvaluated_augmentation_degree_isIso A n
  exact NatIso.isIso_of_isIso_app _

/-- The original augmentation is an isomorphism onto the constant simplicial algebra at `A`. -/
def emEvaluatedAugmentedIsoConst (A : T.Algebra) [IsIso A.a] :
    (emEvaluatedAugmented A).left ≅ (SimplicialObject.const T.Algebra).obj A :=
  @asIso (SimplicialObject T.Algebra) _ _ _ (emEvaluatedAugmented A).hom
    (emEvaluatedAugmented_hom_isIso A)

/-- The forward map is the original augmentation, without replacing its components. -/
@[simp]
theorem emEvaluatedAugmentedIsoConst_hom (A : T.Algebra) [IsIso A.a] :
    (emEvaluatedAugmentedIsoConst A).hom = (emEvaluatedAugmented A).hom := by
  unfold emEvaluatedAugmentedIsoConst
  rfl

end CategoryTheory.Monad
