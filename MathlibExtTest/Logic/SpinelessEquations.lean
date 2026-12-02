/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.SpinelessEquations

open SubstructuralLogic SimpleEquation

-- The one-variable equation x ≤ 1 ∨ x² has a spine with its optional zero column.
private def squareOrUnit : SimpleEquation 1 where
  positive := by decide
  rhs := {0, 2}
  nonempty := ⟨0, by simp⟩
  occurs i := ⟨2, by simp, by change (2 : ℕ) ≠ 0; decide⟩

example : squareOrUnit.Prespinal := by
  apply prespinal_of_spinal
  refine ⟨by decide, fun _ ↦ Nat.zero_lt_one, ?_, fun _ _ ↦ 2, fun _ ↦ by exact Nat.zero_lt_succ 1, ?_, ?_⟩
  · decide
  · intro i j hij
    exact (not_lt_of_ge (Subsingleton.elim j i).le hij).elim
  · decide

-- With columns (2,0) and (1,3), the first column has zero below its pivot. The
-- second column has a nonzero entry above its pivot, so transposing the zero condition fails.
private def twoColumnSpine (i j : Fin 2) : ℕ :=
  if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 1 else 3)

private def twoJoinands : Finset (Fin 2 → ℕ) := {twoColumnSpine 0, twoColumnSpine 1}

example : Spinal (1 : Fin 2 → ℕ) twoJoinands := by
  refine ⟨by decide, ?_, ?_, twoColumnSpine, ?_, ?_, ?_⟩ <;> decide

-- If the left column occurs on the right, no matrix substitution produces a spine.
example (E : SimpleEquation 2) (h : (1 : Fin 2 → ℕ) ∈ E.rhs) : ¬ E.Prespinal :=
  E.spineless_of_one_mem h

-- A substitution by the monoid identity is permitted: its exponent matrix is zero.
example (d : Fin 2 → ℕ) : (0 : Matrix (Fin 1) (Fin 2) ℕ).mulVec d = 0 := by simp
