/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.StableMarriageWithSingles
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin

open MathlibExt.Order
open MathlibExt.GameTheory.Matching.RuralHospitals

#print axioms exists_isStableSingle

example (mp : MPrefsSingle (Fin 0) (Fin 2)) (wp : WPrefsSingle (Fin 0) (Fin 2)) :
    ∃ μ : Fin 0 ≃. Fin 2, IsStableSingle mp wp μ :=
  exists_isStableSingle mp wp

example (mp : MPrefsSingle (Fin 2) (Fin 0)) (wp : WPrefsSingle (Fin 2) (Fin 0)) :
    ∃ μ : Fin 2 ≃. Fin 0, IsStableSingle mp wp μ :=
  exists_isStableSingle mp wp

/-- One agent ranks the other above `none`, while the other ranks `none` first. -/
private def unitOutsideFirst : StrictTotalOrder (Option Unit) where
  lt a b := a = none ∧ b = some ()
  irrefl a := by cases a <;> simp
  trans := by rintro a b c ⟨_, h⟩ ⟨rfl, _⟩; cases h
  total := by rintro (_ | ⟨⟩) (_ | ⟨⟩) <;> simp

example : ∃ μ : Unit ≃. Unit,
    IsStableSingle (fun _ => withSingleLast (α := Unit) {
      lt := fun _ _ => False, irrefl := fun _ => id, trans := fun h _ => h,
      total := fun h => (h (Subsingleton.elim _ _)).elim }) (fun _ => unitOutsideFirst) μ ∧
    μ () = none := by
  let mp : MPrefsSingle Unit Unit := fun _ => withSingleLast {
    lt := fun _ _ => False, irrefl := fun _ => id, trans := fun h _ => h,
    total := fun h => (h (Subsingleton.elim _ _)).elim }
  obtain ⟨μ, hμ⟩ := exists_isStableSingle mp (fun _ => unitOutsideFirst)
  refine ⟨μ, hμ, ?_⟩
  rcases h : μ () with _ | ⟨⟩
  · rfl
  · exact False.elim (hμ.2.1 () ⟨rfl, μ.eq_some_iff.mpr h⟩)
