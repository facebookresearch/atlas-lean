/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Complexity.CycleCoverSubdivision

open ComplexityTheory.SplitArc

private def swapPair : Matrix Bool Bool ℕ := fun i j ↦ if i = j then 0 else 1

#guard subdivide swapPair false true 2 3 none none = 1
#guard subdivide swapPair false true 2 3 (some true) none = 0
#guard subdivide swapPair false true 2 3 none (some true) = 3
#guard subdivide swapPair false true 2 3 (some false) (some true) = 1

-- The old two-cycle contributes one; the detour contributes another six.
example : (subdivide swapPair false true 2 3).permanent = 7 := by
  rw [permanent_subdivide]
  decide

-- Subdividing a loop on a singleton gives a choice of a loop pair or a two-cycle.
private def oneLoop : Matrix (Fin 1) (Fin 1) ℕ := fun _ _ ↦ 1

example : (subdivide oneLoop 0 0 2 3).permanent = 7 := by
  rw [permanent_subdivide]
  decide

-- A dead segment leaves the count unchanged.
example : (subdivide swapPair false true 0 7).permanent = swapPair.permanent := by
  rw [permanent_subdivide]
  simp

example : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (B : Matrix W W ℕ),
    Fintype.card W = 5 ∧ (∀ i j, B i j = 0 ∨ B i j = 1) ∧ B.permanent = 4 := by
  obtain ⟨W, f, d, B, hc, hb, hp⟩ := exists_binary_expansion swapPair
    (fun i j ↦ by cases i <;> cases j <;> decide) false true 3
  exact ⟨W, f, d, B, hc, hb, hp.trans (by decide)⟩
