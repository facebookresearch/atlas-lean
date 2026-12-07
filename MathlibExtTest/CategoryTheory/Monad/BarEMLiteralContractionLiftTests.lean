/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monad.BarEMLiteralContractionLift
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Control.ULift

/-!
The universe-preserving `ULift` monad has an invertible action on `Bool`. In positive
bar degrees its lifted extra degeneracies add a wrapper, whereas its outer faces remove
one. The chosen extra degeneracy of a pointed `Option` algebra does not lift.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite
open SimplicialObject.Augmented

namespace BarEMLiteralContractionLiftTest

private abbrev W := ofTypeMonad ULift.{0, 0}
private def wrapped : W.Algebra where
  A := Bool
  a := ↾fun x : ULift.{0} Bool ↦ x.down
  unit := by ext x; rfl
  assoc := by ext x; rfl

private instance : IsIso wrapped.a where
  out := ⟨↾fun x : Bool ↦ ULift.up x, by ext x; rfl, by ext x; rfl⟩

private abbrev X := emEvaluatedAugmented wrapped
private abbrev e := emExtraAlgebra wrapped

private theorem face1 : (X.left.δ (0 : Fin 3)).f =
    (↾fun x : ULift.{0} (ULift.{0} (ULift.{0} Bool)) ↦ x.down) := by
  change (emEvalAlgebra.map ((emBar wrapped).map (SimplexCategory.δ (0 : Fin 3)).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := W) (R := emRightModule) (L := algebraLeftModule wrapped) 1
    (0 : Fin 3) ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_zero (by rfl)]
  rfl

private theorem face2 : (X.left.δ (0 : Fin 4)).f =
    (↾fun x : ULift.{0} (ULift.{0} (ULift.{0} (ULift.{0} Bool))) ↦ x.down) := by
  change (emEvalAlgebra.map ((emBar wrapped).map (SimplexCategory.δ (0 : Fin 4)).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := W) (R := emRightModule) (L := algebraLeftModule wrapped) 2
    (0 : Fin 4) ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_zero (by rfl)]
  rfl

example : (X.left.δ (0 : Fin 3)).f (ULift.up (ULift.up (ULift.up true))) =
    ULift.up (ULift.up true) := congrArg (fun k ↦ k (ULift.up (ULift.up (ULift.up true)))) face1

example : (X.left.δ (0 : Fin 4)).f (ULift.up (ULift.up (ULift.up (ULift.up false)))) =
    ULift.up (ULift.up (ULift.up false)) :=
  congrArg (fun k ↦ k (ULift.up (ULift.up (ULift.up (ULift.up false))))) face2

private theorem inverseFace (n : ℕ) : X.left.δ (0 : Fin (n + 2)) ≫ e.s n = 𝟙 _ := by
  let := emExtra_s_iso wrapped n
  have h : W.forget.map (faceZero wrapped n) = inv ((emExtra wrapped).s n) :=
    (cancel_epi ((emExtra wrapped).s n)).mp
      (((congrArg (((emExtra wrapped).s n) ≫ ·) (forget_face wrapped n 0)).trans
        ((emExtra wrapped).s_comp_δ₀ n)).trans (IsIso.hom_inv_id _).symm)
  have hi : IsIso (inv ((emExtra wrapped).s n)) := inferInstance
  let : IsIso (W.forget.map (faceZero wrapped n)) := h.symm ▸ hi
  let : IsIso (faceZero wrapped n) := isIso_of_reflects_iso _ W.forget
  unfold e emExtraAlgebra liftedDegeneracy liftInverse
  exact IsIso.hom_inv_id (faceZero wrapped n)

-- Evaluate the inverse of the actual face at an independent candidate preimage.
example : (e.s 1).f (ULift.up (ULift.up true)) = ULift.up (ULift.up (ULift.up true)) := by
  have h := congrArg (fun k ↦ k.f (ULift.up (ULift.up (ULift.up true)))) (inverseFace 1)
  change (e.s 1).f ((X.left.δ (0 : Fin 3)).f (ULift.up (ULift.up (ULift.up true)))) = _ at h
  rw [face1] at h
  exact h

example : (e.s 2).f (ULift.up (ULift.up (ULift.up false))) =
    ULift.up (ULift.up (ULift.up (ULift.up false))) := by
  have h := congrArg (fun k ↦ k.f (ULift.up (ULift.up (ULift.up (ULift.up false))))) (inverseFace 2)
  change (e.s 2).f
    ((X.left.δ (0 : Fin 4)).f (ULift.up (ULift.up (ULift.up (ULift.up false))))) = _ at h
  rw [face2] at h
  exact h

example : e.map W.forget = emExtra wrapped := emExtraAlgebra_map wrapped

private abbrev O : CategoryTheory.Monad Type := ofTypeMonad Option
private def pointed : O.Algebra where
  A := Bool
  a := ↾fun o : Option Bool ↦ o.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

example :
    ¬ ∃ e : ExtraDegeneracy (emEvaluatedAugmented pointed), e.map O.forget = emExtra pointed := by
  rintro ⟨e, he⟩
  have hs : e.s'.f = O.η.app Bool := (congrArg ExtraDegeneracy.s' he).trans (emExtra_s' pointed)
  have h := e.s'.h
  change O.map e.s'.f ≫ O.μ.app Bool = pointed.a ≫ e.s'.f at h
  rw [hs] at h
  have hn := congrArg (fun k : Option Bool ⟶ Option Bool ↦ k none) h
  change (none : Option Bool) = some true at hn
  cases hn

end BarEMLiteralContractionLiftTest
