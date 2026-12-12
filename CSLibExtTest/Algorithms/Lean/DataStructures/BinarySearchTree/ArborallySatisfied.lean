/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.ArborallySatisfied
import Mathlib.Tactic.NormNum

/-! # Tests for arborally satisfied point sets

A two-point diagonal set is not arborally satisfied, and adding the corner makes it an arborally
satisfied superset of the access sequence `[0, 1]` on two keys. -/

@[expose] public section

namespace CSLibExtTest.Algorithms.Lean.DataStructures.BinarySearchTree.ArborallySatisfied

open Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- Two points that differ in both coordinates, with nothing else, are not arborally
satisfied. -/
example : ¬ IsArborallySatisfied {((1 : ℝ), (1 : ℝ)), (2, 2)} := by
  intro h
  obtain ⟨r, hr, h₁, h₂, -, -⟩ :=
    h (1, 1) (by simp) (2, 2) (by simp) (by norm_num) (by norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact h₁ rfl
  · exact h₂ rfl

/-- With the corner `(1, 2)`, the diagonal is an arborally satisfied superset of `[0, 1]`. -/
example :
    IsArborallySatisfiedSuperset ([0, 1] : List (Fin 2)) {((1 : ℝ), (1 : ℝ)), (2, 2), (1, 2)} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp q hq hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hx
        | exact absurd rfl hy
        | exact ⟨(1, 2), by norm_num, by norm_num [Prod.ext_iff], by norm_num [Prod.ext_iff],
        by norm_num [Set.mem_uIcc], by norm_num [Set.mem_uIcc]⟩
  · rintro ⟨i, hi⟩
    rcases i with _ | _ | i
    · norm_num
    · norm_num
    · exact absurd hi (by simp)
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨⟨0, by simp⟩, by norm_num⟩
    · exact ⟨⟨1, by simp⟩, by norm_num⟩
    · exact ⟨⟨1, by simp⟩, by norm_num⟩

end CSLibExtTest.Algorithms.Lean.DataStructures.BinarySearchTree.ArborallySatisfied
