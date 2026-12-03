/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MatrixUpperLeftZero
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Tests of the upper-left zero predicate through its public nonempty-word criterion. -/

private abbrev M := Matrix (Fin 2) (Fin 2) ℤ

private def oneCorner : M := fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

-- An upper-left zero does not require the whole witnessing matrix to vanish.
example : oneCorner ≠ 0 ∧ Matrix.HasUpperLeftZeroProduct {oneCorner} := by
  refine ⟨?_, (Matrix.hasUpperLeftZeroProduct_iff_word _).mpr ?_⟩
  · intro h
    have he := congrArg (fun A : M ↦ A 1 1) h
    norm_num [oneCorner] at he
  · exact ⟨⟨oneCorner, Finset.mem_singleton_self _⟩, [], by decide⟩

private def turn : M := fun i j ↦ if i = j then 1 else if i = 0 then 1 else -1

-- The generator has entry 1; its square has entry 0.
example : turn 0 0 = 1 ∧ Matrix.HasUpperLeftZeroProduct {turn} := by
  refine ⟨by decide, (Matrix.hasUpperLeftZeroProduct_iff_word _).mpr ?_⟩
  let g : ({turn} : Finset M) := ⟨turn, Finset.mem_singleton_self _⟩
  refine ⟨g, [g], ?_⟩
  change (turn * turn) 0 0 = 0
  norm_num [turn, Matrix.mul_apply, Fin.sum_univ_two]

example : ¬Matrix.HasUpperLeftZeroProduct (∅ : Finset M) := by
  intro h
  obtain ⟨g, _, _⟩ := (Matrix.hasUpperLeftZeroProduct_iff_word _).mp h
  exact (Finset.notMem_empty g.val) g.property

private theorem foldl_identity (xs : List ({1} : Finset M)) :
    xs.foldl (fun P x ↦ P * x.val) (1 : M) = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.val = 1 := Finset.mem_singleton.mp x.property
    rw [List.foldl_cons, hx, mul_one, ih]

example : ¬Matrix.HasUpperLeftZeroProduct ({1} : Finset M) := by
  intro h
  obtain ⟨g, gs, he⟩ := (Matrix.hasUpperLeftZeroProduct_iff_word _).mp h
  have hg : g.val = 1 := Finset.mem_singleton.mp g.property
  rw [hg, foldl_identity] at he
  norm_num [Matrix.one_apply] at he
