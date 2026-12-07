/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.AugmentedBarEMBaseChange

/-!
# Composition of algebra-valued augmented bar comparisons

The augmented bar comparison for a composite strong base change agrees with the two
successive comparisons, using the Eilenberg–Moore lift and augmented whiskering compositors.
-/

public noncomputable section

open CategoryTheory Opposite
open SimplicialObject.Augmented

namespace CategoryTheory.Monad.StrongEMBaseChange

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {E : Type uE} [Category.{vE} E]
  {T : Monad C} {S : Monad D} {U : Monad E} {F : C ⥤ D} {G : D ⥤ E}
  (M : StrongEMBaseChange T S F) (N : StrongEMBaseChange S U G)

private theorem forget_barMap (X Y : U.Algebra) (φ : X ⟶ Y) (n : ℕ) :
    U.forget.map (((whiskeringObj _ _ emEvalAlgebra).map (emHom φ)).left.app
      (op (SimplexCategory.mk n))) = (resolutionHom φ).left.app (op (SimplexCategory.mk n)) := by
  let d := op (SimplexCategory.mk n)
  have h := congrArg (fun k : emLiteralAugmented X ⟶ resolutionAugmented Y ↦ k.left.app d)
    (emLiteralResolution_naturality φ)
  change (emLiteralHom φ).left.app d ≫ (emLiteralIso Y).hom.left.app d =
    (emLiteralIso X).hom.left.app d ≫ (resolutionHom φ).left.app d at h
  rw [emLiteralIso_hom_left_app, emLiteralIso_hom_left_app] at h
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

private theorem degree_comp_carrier (A : T.Algebra) (n : ℕ) :
    ((M.comp N).resolutionDegreeIso A n).hom ≫
        (resolutionHom ((M.liftCompIso N).hom.app A)).left.app (op (SimplexCategory.mk n)) =
      G.map (M.resolutionDegreeIso A n).hom ≫
        (N.resolutionDegreeIso (M.lift.obj A) n).hom := by
  let d := op (SimplexCategory.mk n)
  let X := (whiskeringObj C E (F ⋙ G)).obj (resolutionAugmented A)
  let Y := resolutionAugmented (N.lift.obj (M.lift.obj A))
  have h := congrArg (fun k : X ⟶ Y ↦ k.left.app d)
    (NatTrans.congr_app (M.resolutionAugmentedNatIso_comp N) A)
  change ((M.comp N).resolutionAugmentedIso A).hom.left.app d ≫
      (resolutionHom ((M.liftCompIso N).hom.app A)).left.app d =
    (whiskeringObjCompIso F G |>.hom.app (resolutionAugmented A)).left.app d ≫
      G.map ((M.resolutionAugmentedIso A).hom.left.app d) ≫
        (N.resolutionAugmentedIso (M.lift.obj A)).hom.left.app d at h
  rw [resolutionAugmentedIso_hom_left_app_mk, resolutionAugmentedIso_hom_left_app_mk,
    resolutionAugmentedIso_hom_left_app_mk, whiskeringObjCompIso_hom_app_hom_left_app] at h
  exact h.trans (Category.id_comp _)

private theorem forget_comparison (A : T.Algebra) (n : ℕ) :
    S.forget.map ((M.emEvaluatedAugmentedIso A).hom.left.app (op (SimplexCategory.mk n))) =
      (M.resolutionDegreeIso A n).hom :=
  (congrArg S.forget.map (M.emEvaluatedAugmentedIso_hom_left_app A n)).trans
    (M.forget_emEvaluatedDegreeIso_hom A n)

/-- Successive algebra-valued augmented bar comparisons give the comparison along the composite,
with the actual lift compositor on source and target and the augmented whiskering compositor
on the source. -/
theorem emEvaluatedAugmentedIso_comp (A : T.Algebra) :
    ((M.comp N).emEvaluatedAugmentedIso A).hom ≫
        (whiskeringObj _ _ emEvalAlgebra).map (emHom ((M.liftCompIso N).hom.app A)) =
      ((whiskering _ _).map (M.liftCompIso N).hom).app (emEvaluatedAugmented A) ≫
        (whiskeringObjCompIso M.lift N.lift).hom.app (emEvaluatedAugmented A) ≫
          (whiskeringObj _ _ N.lift).map ((M.emEvaluatedAugmentedIso A).hom) ≫
            (N.emEvaluatedAugmentedIso (M.lift.obj A)).hom := by
  refine SimplicialObject.Augmented.hom_ext _ _ ?_ ?_
  · apply NatTrans.ext
    funext Δ
    obtain ⟨⟨n⟩⟩ := Δ
    let d := op (SimplexCategory.mk n)
    let W := (whiskeringObjCompIso M.lift N.lift).hom.app (emEvaluatedAugmented A)
    let φ := (M.liftCompIso N).hom.app A
    apply U.forget.map_injective
    change U.forget.map (((M.comp N).emEvaluatedAugmentedIso A).hom.left.app d) ≫
        U.forget.map (((whiskeringObj _ _ emEvalAlgebra).map (emHom φ)).left.app d) =
      U.forget.map ((M.liftCompIso N).hom.app ((emEvaluatedAugmented A).left.obj d)) ≫
        U.forget.map (W.left.app d) ≫
          G.map (S.forget.map ((M.emEvaluatedAugmentedIso A).hom.left.app d)) ≫
            U.forget.map ((N.emEvaluatedAugmentedIso (M.lift.obj A)).hom.left.app d)
    have hW := (congrArg U.forget.map
      (whiskeringObjCompIso_hom_app_hom_left_app M.lift N.lift (emEvaluatedAugmented A) d)).trans
        (U.forget.map_id _)
    have hMN := (M.comp N).forget_comparison A n
    have hM := M.forget_comparison A n
    have hN := N.forget_comparison (M.lift.obj A) n
    have hs := congrArg₂ (fun k l ↦ k ≫ l) hMN (forget_barMap _ _ φ n)
    have ht := congrArg₂ (fun k l ↦ k ≫ l) (congrArg G.map hM) hN
    let m := G.map (S.forget.map ((M.emEvaluatedAugmentedIso A).hom.left.app d))
    let t := U.forget.map ((N.emEvaluatedAugmentedIso (M.lift.obj A)).hom.left.app d)
    have hW' := congrArg (fun k ↦ k ≫ m ≫ t) hW
    refine hs.trans ((M.degree_comp_carrier N A n).trans ?_)
    exact ht.symm.trans ((Category.id_comp _).symm.trans
      ((Category.id_comp _).symm.trans (congrArg (fun k ↦ 𝟙 _ ≫ k) hW'.symm)))
  · apply U.forget.map_injective
    let W := (whiskeringObjCompIso M.lift N.lift).hom.app (emEvaluatedAugmented A)
    change U.forget.map (((M.comp N).emEvaluatedAugmentedIso A).hom.right) ≫ 𝟙 _ =
      𝟙 _ ≫ U.forget.map W.right ≫ G.map (S.forget.map ((M.emEvaluatedAugmentedIso A).hom.right)) ≫
        U.forget.map ((N.emEvaluatedAugmentedIso (M.lift.obj A)).hom.right)
    let X := G.obj (F.obj A.A)
    have hw : U.forget.map W.right = 𝟙 X := by
      exact (congrArg U.forget.map
        (whiskeringObjCompIso_hom_app_hom_right M.lift N.lift (emEvaluatedAugmented A))).trans
        (U.forget.map_id _)
    have h₁ : U.forget.map (((M.comp N).emEvaluatedAugmentedIso A).hom.right) = 𝟙 X :=
      (congrArg U.forget.map ((M.comp N).emEvaluatedAugmentedIso_hom_right A)).trans
        (U.forget.map_id _)
    have h₂ : G.map (S.forget.map ((M.emEvaluatedAugmentedIso A).hom.right)) = 𝟙 X :=
      (congrArg (fun k ↦ G.map (S.forget.map k)) (M.emEvaluatedAugmentedIso_hom_right A)).trans
        ((congrArg G.map (S.forget.map_id _)).trans (G.map_id _))
    have h₃ : U.forget.map ((N.emEvaluatedAugmentedIso (M.lift.obj A)).hom.right) = 𝟙 X :=
      (congrArg U.forget.map (N.emEvaluatedAugmentedIso_hom_right (M.lift.obj A))).trans
        (U.forget.map_id _)
    have reduce : 𝟙 X ≫ 𝟙 X ≫ 𝟙 X ≫ 𝟙 X = 𝟙 X := by simp only [Category.id_comp]
    exact (congrArg (fun k ↦ k ≫ 𝟙 X) h₁).trans
      ((Category.id_comp _).trans
        ((congrArg₂ (fun k l ↦ 𝟙 X ≫ U.forget.map W.right ≫ k ≫ l) h₂ h₃).trans
          ((congrArg (fun k ↦ 𝟙 X ≫ k ≫ 𝟙 X ≫ 𝟙 X) hw).trans reduce)).symm)

end CategoryTheory.Monad.StrongEMBaseChange
