/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.SlowCubeRotationNim

/-! # Checks of the slow rotation Nim classification -/

namespace MetaMathlibExt

variable (P : Set (Fin 6 → ℕ))
  (hP : ∀ p, p ∈ P ↔ ∀ q, (CubeRotationMove p q ∧ ∀ k, p k ≤ q k + 1) → q ∉ P)

-- The smaller faces can be odd while the larger faces are even.
example : ![1, 3, 1, 2, 4, 6] ∈ P := by
  apply (slowCubeRotationNim_pPositions P hP _ (by decide) (by decide) (by decide)).2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact Or.inr (Or.inr (Or.inl (by funext k; fin_cases k <;> rfl)))

-- A legal move from an all-odd position can reverse the order of an opposite pair.
example : ![1, 1, 1, 0, 1, 1] ∉ P := by
  let p : Fin 6 → ℕ := ![1, 1, 1, 1, 1, 1]
  let q : Fin 6 → ℕ := ![1, 1, 1, 0, 1, 1]
  have hp : p ∈ P := by
    apply (slowCubeRotationNim_pPositions P hP p (by decide) (by decide) (by decide)).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact Or.inr (Or.inr (Or.inr (by funext k; fin_cases k <;> rfl)))
  have hm : CubeRotationMove p q := by
    refine ⟨0, 1, by decide, ?_, ?_, ?_⟩
    · intro k
      fin_cases k <;> decide
    · intro h
      have e : (0 : ℕ) = 1 := congrFun h 3
      omega
    · intro k hk₀ hk₁ hk₃ hk₄
      fin_cases k <;> first | rfl | contradiction
  have hs : ∀ k, p k ≤ q k + 1 := by
    intro k
    fin_cases k <;> decide
  exact (hP p).mp hp q ⟨hm, hs⟩

end MetaMathlibExt
