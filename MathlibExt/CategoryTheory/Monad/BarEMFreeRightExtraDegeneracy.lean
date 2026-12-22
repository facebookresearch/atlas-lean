/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore

/-!
# The right extra degeneracy of the evaluated bar of a free algebra

On the free algebra on `X`, the algebra section has carrier map `T.map (η_X)`.
It inserts the unit at the end opposite the carrier contraction, whose section is
`η_(T X)`. The algebra section and the iterated insertions below use the original
augmentation and simplicial operators.
-/

public noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

private abbrev freeBar (X : C) := emEvaluatedAugmented (T.free.obj X)
private abbrev point : Discrete PUnit.{1} := ⟨PUnit.unit⟩

private theorem freeBar_face (X : C) {n : ℕ} (i : Fin (n + 2)) :
    (freeBar (T := T) X).left.δ i =
      barFaceApp (T := T) (R := emRightModule) (L := algebraLeftModule (T.free.obj X))
        n i point := by
  change emEvalAlgebra.map ((emBar (T.free.obj X)).map (SimplexCategory.δ i).op) = _
  rw [emBar_map_δ_op]
  rfl

private theorem freeBar_degeneracy (X : C) {n : ℕ} (i : Fin (n + 1)) :
    (freeBar (T := T) X).left.σ i =
      T.free.map (barEtaAtPos T n i (T.obj X)) := by
  change emEvalAlgebra.map ((emBar (T.free.obj X)).map (SimplexCategory.σ i).op) = _
  rw [emBar_map_σ_op]
  rfl

private theorem freeBar_augmentation_zero (X : C) :
    (freeBar (T := T) X).hom.app (op (SimplexCategory.mk 0)) = emAction.app X := by
  apply Algebra.Hom.ext
  change T.forget.map ((freeBar (T := T) X).hom.app (op (SimplexCategory.mk 0))) = T.μ.app X
  exact (whiskeringObj_obj_hom_app_mk T.forget (freeBar (T := T) X) 0).symm.trans
    (emLiteralAugmented_hom_zero (T.free.obj X))

private abbrev insertUnit (X : C) (n : ℕ) :
    (freeBar (T := T) X).left.obj (op (SimplexCategory.mk n)) ⟶
      (freeBar (T := T) X).left.obj (op (SimplexCategory.mk (n + 1))) :=
  T.free.map ((monadPow T n).map (T.map (T.η.app X)))

private theorem insertUnit_face (X : C) (n : ℕ) (i : Fin (n + 2)) :
    insertUnit (T := T) X (n + 1) ≫ (freeBar (T := T) X).left.δ i.castSucc =
      (freeBar (T := T) X).left.δ i ≫ insertUnit (T := T) X n := by
  rw [freeBar_face, freeBar_face]
  cases i using Fin.cases with
  | zero =>
    rw [barFaceApp_of_val_zero rfl, barFaceApp_of_val_zero rfl, rightActionPow_succ]
    exact rightActionPow_naturality T emRightModule n (T.map (T.η.app X))
  | succ j =>
    cases j using Fin.lastCases with
    | last =>
      rw [barFaceApp_of_middle (k := Fin.last n) rfl, barFaceApp_of_val_last rfl,
        algebraLeftModule_action_app]
      have hrev : (Fin.last n).rev = 0 := Fin.ext (by simp)
      rw [barMuAtPos_rev, hrev]
      let F := monadPow T n ⋙ T.free
      change F.map (T.map (T.map (T.η.app X))) ≫ F.map (T.μ.app (T.obj X)) =
        F.map (T.μ.app X) ≫ F.map (T.map (T.η.app X))
      rw [← F.map_comp, ← F.map_comp]
      exact F.congr_map (T.μ.naturality (T.η.app X))
    | cast j =>
      rw [barFaceApp_of_middle (k := j.castSucc) rfl, barFaceApp_of_middle (k := j) rfl,
        barMuAtPos_rev, barMuAtPos_rev, fin_rev_castSucc]
      change T.free.map ((monadPow T (n + 1)).map (T.map (T.η.app X))) ≫
          T.free.map (muAtPos T (n + 1) j.rev.succ (T.obj X)) =
        T.free.map (muAtPos T n j.rev (T.obj X)) ≫
          T.free.map ((monadPow T n).map (T.map (T.η.app X)))
      rw [show muAtPos T (n + 1) j.rev.succ (T.obj X) =
        muAtPos T n j.rev (T.obj (T.obj X)) from muAtPos_succ_eq n j.rev (T.obj X)]
      rw [← T.free.map_comp, ← T.free.map_comp]
      exact T.free.congr_map (muAtPos_naturality T n j.rev (T.map (T.η.app X)))

/-- The actual evaluated bar of a free algebra has a right extra degeneracy. Its section
is `free.map (η_X)`, and the higher maps insert the same unit at the innermost end. -/
def emEvaluatedFreeRightExtraDegeneracy (X : C) :
    RightExtraDegeneracy (emEvaluatedAugmented (T.free.obj X)) where
  s' := T.free.map (T.η.app X)
  s := insertUnit X
  s'_comp_ε := by
    rw [freeBar_augmentation_zero]
    exact Algebra.Hom.ext (T.right_unit X)
  s₀_comp_δ₀ := by
    rw [freeBar_face, barFaceApp_of_val_zero rfl, rightActionPow_zero,
      freeBar_augmentation_zero]
    exact (emAction (T := T)).naturality (T.η.app X)
  s_comp_δ_last n := by
    rw [freeBar_face, barFaceApp_of_val_last rfl, algebraLeftModule_action_app]
    let F := monadPow T n ⋙ T.free
    change F.map (T.map (T.η.app X)) ≫ F.map (T.μ.app X) = 𝟙 (F.obj (T.obj X))
    exact (F.map_comp _ _).symm.trans ((F.congr_map (T.right_unit X)).trans (F.map_id _))
  s_comp_δ := insertUnit_face X
  s_comp_σ n i := by
    rw [freeBar_degeneracy, freeBar_degeneracy, barEtaAtPos_rev, barEtaAtPos_rev,
      fin_rev_castSucc]
    rw [show etaAtPos T (n + 1) i.rev.succ (T.obj X) =
      etaAtPos T n i.rev (T.obj (T.obj X)) from etaAtPos_succ_eq n i.rev (T.obj X)]
    change T.free.map ((monadPow T n).map (T.map (T.η.app X))) ≫
        T.free.map (etaAtPos T n i.rev (T.obj (T.obj X))) =
      T.free.map (etaAtPos T n i.rev (T.obj X)) ≫
        T.free.map ((monadPow T (n + 1)).map (T.map (T.η.app X)))
    rw [← T.free.map_comp, ← T.free.map_comp]
    exact T.free.congr_map (etaAtPos_naturality T n i.rev (T.map (T.η.app X)))

/-- The section of the original augmentation is the free algebra map on the monad unit. -/
theorem emEvaluatedFreeRightExtraDegeneracy_s' (X : C) :
    (emEvaluatedFreeRightExtraDegeneracy (T := T) X).s' = T.free.map (T.η.app X) := by
  unfold emEvaluatedFreeRightExtraDegeneracy
  rfl

/-- In degree `n`, the extra degeneracy is the free algebra map on the iterated unit insertion. -/
theorem emEvaluatedFreeRightExtraDegeneracy_s (X : C) (n : ℕ) :
    (emEvaluatedFreeRightExtraDegeneracy (T := T) X).s n =
      T.free.map ((monadPow T n).map (T.map (T.η.app X))) := by
  unfold emEvaluatedFreeRightExtraDegeneracy
  rfl

end CategoryTheory.Monad
