/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.ComputableReduction
import MathlibExt.GroupTheory.FreeGroup.WordProblem

/-! # Tests for the word problem in free groups of finite rank -/

open FreeGroup MathlibExt.GroupTheory.WordProblemSolvableShared

-- There are no letters at rank zero: the only input word represents the identity.
example (w : List (Fin 0 × Bool)) : FreeGroup.mk w = 1 := by
  cases w with
  | nil => rfl
  | cons a _ => exact Fin.elim0 a.1

-- The middle pair cancels, exposing another inverse pair.
example : FreeGroup.mk ([(0, true), (1, false), (1, true), (0, false)] :
    List (Fin 2 × Bool)) = 1 := by
  rw [← toWord_eq_nil_iff, toWord_mk]
  decide

-- Equal signs do not cancel, even in rank one.
example : FreeGroup.mk ([(0, true), (0, true)] : List (Fin 1 × Bool)) ≠ 1 := by
  intro h
  have hempty := toWord_eq_nil_iff.mpr h
  rw [toWord_mk] at hempty
  exact (by decide : reduce ([(0, true), (0, true)] : List (Fin 1 × Bool)) ≠ []) hempty

-- The shared reduction proof is also available to clients directly.
example : Primrec (reduce : List (Fin 2 × Bool) → List (Fin 2 × Bool)) :=
  MetaMathlibExt.primrec_free_group_reduce

example : WordProblemSolvable (MonoidHom.id (FreeGroup (Fin 2))) :=
  MetaMathlibExt.word_problem_solvable_id 2
