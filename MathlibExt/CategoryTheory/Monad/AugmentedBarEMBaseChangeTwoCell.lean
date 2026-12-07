/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.AugmentedBarEMBaseChange

/-!
# Two-cell coherence of algebra-valued augmented bar base change

A compatible transformation of strong base-change morphisms lifts to a transformation
of algebra functors. Applying it to the evaluated augmented bar intertwines the two
algebra-valued bar comparisons with the map of bars of the transported algebras.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Monad

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {T : Monad C} {S : Monad D}

/-- Evaluate the augmented free-bar map of an algebra morphism at the unique index point. -/
def emEvaluatedHom {A A' : T.Algebra} (φ : A ⟶ A') :
    emEvaluatedAugmented A ⟶ emEvaluatedAugmented A' :=
  (SimplicialObject.Augmented.whiskeringObj _ _ emEvalAlgebra).map (emHom φ)

private theorem forget_emEvaluatedHom_app {A A' : T.Algebra} (φ : A ⟶ A') (n : ℕ) :
    T.forget.map ((emEvaluatedHom φ).left.app (op (SimplexCategory.mk n))) =
      (resolutionHom φ).left.app (op (SimplexCategory.mk n)) := by
  let Δ := op (SimplexCategory.mk n)
  have h := congrArg (fun k : emLiteralAugmented A ⟶ resolutionAugmented A' ↦ k.left.app Δ)
    (emLiteralResolution_naturality φ)
  change (emLiteralHom φ).left.app Δ ≫ (emLiteralIso A').hom.left.app Δ =
    (emLiteralIso A).hom.left.app Δ ≫ (resolutionHom φ).left.app Δ at h
  rw [emLiteralIso_hom_left_app, emLiteralIso_hom_left_app] at h
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

namespace StrongEMBaseChange

variable {F₁ F₂ : C ⥤ D} {M₁ : StrongEMBaseChange T S F₁} {M₂ : StrongEMBaseChange T S F₂}

private theorem carrier_square (α : EMBaseChange.TwoCell M₁.toEMBaseChange M₂.toEMBaseChange)
    (A : T.Algebra) (n : ℕ) :
    α.carrier.app ((resolutionBar A).obj (op (SimplexCategory.mk n))) ≫
        (M₂.resolutionDegreeIso A n).hom =
      (M₁.resolutionDegreeIso A n).hom ≫
        (resolutionHom (α.lift.app A)).left.app (op (SimplexCategory.mk n)) := by
  let E := (SimplicialObject.Augmented.whiskeringObj C D F₁).obj (resolutionAugmented A)
  let G := resolutionAugmented (M₂.lift.obj A)
  have h := congrArg (fun k : E ⟶ G ↦ k.left.app (op (SimplexCategory.mk n)))
    (NatTrans.congr_app (resolutionAugmentedNatIso_twoCell α) A)
  change α.carrier.app ((resolutionBar A).obj (op (SimplexCategory.mk n))) ≫
      (M₂.resolutionAugmentedIso A).hom.left.app (op (SimplexCategory.mk n)) =
    (M₁.resolutionAugmentedIso A).hom.left.app (op (SimplexCategory.mk n)) ≫
      (resolutionHom (α.lift.app A)).left.app (op (SimplexCategory.mk n)) at h
  rw [resolutionAugmentedIso_hom_left_app_mk, resolutionAugmentedIso_hom_left_app_mk] at h
  exact h

/-- The actual lifted two-cell intertwines the algebra-valued augmented bar comparisons,
including the map of transported algebras on the augmentation targets. -/
theorem emEvaluatedAugmentedIso_twoCell
    (α : EMBaseChange.TwoCell M₁.toEMBaseChange M₂.toEMBaseChange) (A : T.Algebra) :
    (((SimplicialObject.Augmented.whiskering T.Algebra S.Algebra).map α.lift).app
      (emEvaluatedAugmented A)) ≫ (M₂.emEvaluatedAugmentedIso A).hom =
    (M₁.emEvaluatedAugmentedIso A).hom ≫ emEvaluatedHom (α.lift.app A) := by
  refine SimplicialObject.Augmented.hom_ext _ _ ?_ ?_
  · apply NatTrans.ext
    funext Δ
    obtain ⟨⟨n⟩⟩ := Δ
    apply S.forget.map_injective
    let d := op (SimplexCategory.mk n)
    change S.forget.map (α.lift.app ((emEvaluatedAugmented A).left.obj d)) ≫
        S.forget.map ((M₂.emEvaluatedAugmentedIso A).hom.left.app d) =
      S.forget.map ((M₁.emEvaluatedAugmentedIso A).hom.left.app d) ≫
        S.forget.map ((emEvaluatedHom (α.lift.app A)).left.app d)
    have h₁ := (congrArg S.forget.map (M₁.emEvaluatedAugmentedIso_hom_left_app A n)).trans
      (M₁.forget_emEvaluatedDegreeIso_hom A n)
    have h₂ := (congrArg S.forget.map (M₂.emEvaluatedAugmentedIso_hom_left_app A n)).trans
      (M₂.forget_emEvaluatedDegreeIso_hom A n)
    exact (congrArg (fun k ↦ α.carrier.app ((resolutionBar A).obj d) ≫ k) h₂).trans
      ((carrier_square α A n).trans
        (congrArg₂ (fun k l ↦ k ≫ l) h₁ (forget_emEvaluatedHom_app (α.lift.app A) n)).symm)
  · change α.lift.app A ≫ (M₂.emEvaluatedAugmentedIso A).hom.right =
      (M₁.emEvaluatedAugmentedIso A).hom.right ≫ α.lift.app A
    exact (congrArg (fun k ↦ α.lift.app A ≫ k) (M₂.emEvaluatedAugmentedIso_hom_right A)).trans
      ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
        (congrArg (fun k ↦ k ≫ α.lift.app A) (M₁.emEvaluatedAugmentedIso_hom_right A)).symm))

end StrongEMBaseChange

end CategoryTheory.Monad
