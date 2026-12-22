/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore

/-! # Invertibility of the first face of the evaluated Eilenberg–Moore bar -/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

private theorem multiplication_isIso_iff_action (A : T.Algebra) :
    IsIso (T.μ.app A.A) ↔ IsIso A.a := by
  constructor
  · intro h
    let : IsIso (T.μ.app A.A) := h
    have sections : T.η.app (T.obj A.A) = T.map (T.η.app A.A) :=
      (cancel_mono (T.μ.app A.A)).mp ((T.left_unit A.A).trans (T.right_unit A.A).symm)
    refine ⟨⟨T.η.app A.A, ?_, A.unit⟩⟩
    calc
      A.a ≫ T.η.app A.A = T.η.app (T.obj A.A) ≫ T.map A.a := T.η.naturality A.a
      _ = 𝟙 _ := by
        rw [sections, ← T.map_comp, A.unit]
        exact T.toFunctor.map_id A.A
  · intro h
    let : IsIso A.a := h
    have unit_inv : T.η.app A.A = inv A.a :=
      (cancel_mono A.a).mp (A.unit.trans (IsIso.inv_hom_id A.a).symm)
    let : IsIso (T.map (T.η.app A.A)) := by
      rw [unit_inv]
      exact (T.toFunctor.mapIso ((asIso A.a).symm)).isIso_hom
    exact IsIso.of_isIso_fac_left (T.right_unit A.A)

private theorem rightActionPow_isIso_iff_action (n : ℕ) (A : T.Algebra) :
    IsIso (rightActionPow T emRightModule n A.A) ↔ IsIso A.a := by
  induction n generalizing A with
  | zero =>
    change IsIso ((emAction (T := T)).app A.A) ↔ IsIso A.a
    exact (isIso_iff_of_reflects_iso _ T.forget).symm.trans
      (multiplication_isIso_iff_action A)
  | succ n ih =>
    rw [rightActionPow_succ]
    exact (ih (T.free.obj A.A)).trans (multiplication_isIso_iff_action A)

/-- In every successor degree the original first face of the evaluated bar is an
isomorphism exactly when the algebra action is. This face is the EM right-module action
iterated on the algebra carrier. -/
theorem emEvaluatedAugmented_firstFace_isIso_iff (A : T.Algebra) (n : ℕ) :
    IsIso ((emEvaluatedAugmented A).left.δ (0 : Fin (n + 2))) ↔ IsIso A.a := by
  rw [emEvaluatedAugmented_left]
  change IsIso (emEvalAlgebra.map ((emBar A).map (SimplexCategory.δ (0 : Fin (n + 2))).op)) ↔ _
  rw [emBar_map_δ_op]
  change IsIso (barFaceApp (T := T) (R := emRightModule) (L := algebraLeftModule A) n
    (0 : Fin (n + 2)) ⟨PUnit.unit⟩) ↔ _
  rw [barFaceApp_of_val_zero rfl]
  exact rightActionPow_isIso_iff_action n A

end CategoryTheory.Monad
