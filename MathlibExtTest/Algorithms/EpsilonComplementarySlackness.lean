/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algorithms.EpsilonComplementarySlackness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

open AssignmentDual

private def cost : Fin 2 → Fin 2 → ℤ := ![![3, 1], ![2, 5]]

private def prices : Fin 2 → ℤ := ![0, 1]

-- Row zero: min(3 + 0, 1 + 1) = 2. Row one: min(2 + 0, 5 + 1) = 2.
example : rowPotential cost prices 0 = 2 := by decide

example : rowPotential cost prices 1 = 2 := by decide

-- The row potential is a lower bound on every adjusted cost in its row.
example {n : ℕ} (c : Fin n → Fin n → ℤ) (p : Fin n → ℤ) (i k : Fin n) :
    rowPotential c p i ≤ c i k + p k :=
  Finset.inf'_le _ (Finset.mem_univ k)

-- Epsilon-complementary slackness is preserved by enlarging the tolerance.
example {n : ℕ} (c : Fin n → Fin n → ℤ) (p : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) {ε ε' : ℝ}
    (h : epsilonComplementarySlackness c p σ ε) (hle : ε ≤ ε') :
    epsilonComplementarySlackness c p σ ε' :=
  ⟨h.1.trans hle, fun i ↦ (h.2 i).trans (by linarith)⟩

-- A negative tolerance never satisfies the condition.
example {n : ℕ} (c : Fin n → Fin n → ℤ) (p : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    ¬ epsilonComplementarySlackness c p σ (-1) := fun h ↦ by linarith [h.1]
