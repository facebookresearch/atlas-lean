/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore
public import Mathlib.CategoryTheory.Monad.Coequalizer

/-! # The colimit of the original evaluated Eilenberg–Moore bar -/

public noncomputable section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

private abbrev zeroSimplex := op (SimplexCategory.mk 0)

private theorem firstFace_eq_beck (A : T.Algebra) :
    (emEvaluatedAugmented A).left.δ (0 : Fin 2) = FreeCoequalizer.bottomMap A := by
  change emEvalAlgebra.map ((emBar A).map (SimplexCategory.δ (0 : Fin 2)).op) = _
  rw [emBar_map_δ_op]
  change barFaceApp (T := T) (R := emRightModule) (L := algebraLeftModule A) 0
    (0 : Fin 2) ⟨PUnit.unit⟩ = _
  rw [barFaceApp_of_val_zero rfl, rightActionPow_zero]
  exact Algebra.Hom.ext (emRightModule_action_f A.A)

private theorem lastFace_eq_beck (A : T.Algebra) :
    (emEvaluatedAugmented A).left.δ (1 : Fin 2) = FreeCoequalizer.topMap A := by
  change emEvalAlgebra.map ((emBar A).map (SimplexCategory.δ (1 : Fin 2)).op) = _
  rw [emBar_map_δ_op]
  change barFaceApp (T := T) (R := emRightModule) (L := algebraLeftModule A) 0
    (1 : Fin 2) ⟨PUnit.unit⟩ = _
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app]
  rfl

/-- The cocone whose legs are the original evaluated bar augmentation, with vertex `A`. -/
@[expose] def emEvaluatedAugmentationCocone (A : T.Algebra) :
    Cocone (emEvaluatedAugmented A).left where
  pt := A
  ι := (emEvaluatedAugmented A).hom

private theorem augmentation_zero_eq_beck (A : T.Algebra) :
    (emEvaluatedAugmentationCocone A).ι.app zeroSimplex = (beckAlgebraCofork A).π := by
  apply Algebra.Hom.ext
  change T.forget.map ((emEvaluatedAugmented A).hom.app zeroSimplex) = A.a
  exact (SimplicialObject.Augmented.whiskeringObj_obj_hom_app_mk
    T.forget (emEvaluatedAugmented A) 0).symm.trans (emLiteralAugmented_hom_zero A)

private def restrictToBeck (A : T.Algebra) (s : Cocone (emEvaluatedAugmented A).left) :
    Cofork (FreeCoequalizer.topMap A) (FreeCoequalizer.bottomMap A) :=
  Cofork.ofπ (s.ι.app zeroSimplex) (by
    rw [← firstFace_eq_beck, ← lastFace_eq_beck]
    exact (s.w (SimplexCategory.δ (1 : Fin 2)).op).trans
      (s.w (SimplexCategory.δ (0 : Fin 2)).op).symm)

/-- The original evaluated augmentation exhibits `A` as the colimit of its algebra-valued
simplicial bar. The two faces in degree one give the Beck coequalizer; cocone identities
along vertices determine the factors in every degree from the factor in degree zero. -/
def emEvaluatedAugmentationIsColimit (A : T.Algebra) :
    IsColimit (emEvaluatedAugmentationCocone A) := by
  let c := emEvaluatedAugmentationCocone A
  let h := beckAlgebraCoequalizer A
  refine ⟨fun s ↦ h.desc (restrictToBeck A s), ?_, ?_⟩
  · intro s Δ
    let vertex : Δ ⟶ zeroSimplex := (SimplexCategory.const (SimplexCategory.mk 0) Δ.unop 0).op
    let d : A ⟶ s.pt := h.desc (restrictToBeck A s)
    have h₀ : c.ι.app zeroSimplex ≫ d = s.ι.app zeroSimplex :=
      (augmentation_zero_eq_beck A).symm ▸ Cofork.IsColimit.π_desc h
    let f := (emEvaluatedAugmented A).left.map vertex
    calc
      c.ι.app Δ ≫ d = (f ≫ c.ι.app zeroSimplex) ≫ d :=
        congrArg (fun k : (emEvaluatedAugmented A).left.obj Δ ⟶ A ↦ k ≫ d) (c.w vertex).symm
      _ = f ≫ (c.ι.app zeroSimplex ≫ d) := Category.assoc _ _ _
      _ = f ≫ s.ι.app zeroSimplex := congrArg (f ≫ ·) h₀
      _ = s.ι.app Δ := s.w vertex
  · intro s m hm
    apply Cofork.IsColimit.hom_ext h
    have h₀ : (beckAlgebraCofork A).π ≫ m = s.ι.app zeroSimplex :=
      (augmentation_zero_eq_beck A) ▸ hm zeroSimplex
    exact h₀.trans (Cofork.IsColimit.π_desc h (t := restrictToBeck A s)).symm

end CategoryTheory.Monad
