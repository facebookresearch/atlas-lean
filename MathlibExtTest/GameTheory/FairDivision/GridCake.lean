/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.GridCake
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.FairDivision.GridCake

open MathlibExt.GameTheory.FairDivision.GridCake

-- Non-power-of-two searches, including crossings in the very first and the very last cell.
example : bracket (fun j => decide (6 ≤ j)) 4 0 9 = 5 ∧
    bracket (fun j => decide (1 ≤ j)) 4 0 9 = 0 ∧
    bracket (fun j => decide (9 ≤ j)) 4 0 9 = 8 := by decide

-- At a median only the suitable orientation need be envy-free. At two medians both are.
example : envy true (1 / 2) (1 / 4) = 0 ∧ envy false (1 / 2) (1 / 4) = 1 / 2 ∧
    ∀ b, envy b (1 / 2) (1 / 2) = 0 := by
  refine ⟨?_, ?_, fun b => ?_⟩ <;> norm_num [envy]

private noncomputable def f : ℕ → ℝ | 0 => 0 | 1 => 49 / 100 | 2 => 9 / 10 | _ => 1
private noncomputable def g : ℕ → ℝ | 0 => 0 | 1 => 1 / 10 | 2 => 4 / 5 | _ => 1

-- Both left values first exceed half at node 2, but accepting that node is suboptimal.
-- Global optimality is over every legal index and orientation, not merely the two candidates.
example : IsLeast {z | ∃ j ≤ 3, ∃ b, z = envy b (f j) (g j)} (1 / 50) ∧
    gap (f 2) (g 2) = 3 / 5 := by
  have mono (h : ℕ → ℝ) (hh : h = f ∨ h = g) : MonotoneOn h (Set.Iic 3) := by
    intro a ha b hb le; change a ≤ 3 at ha; change b ≤ 3 at hb
    rcases hh with rfl | rfl <;> interval_cases a <;> interval_cases b <;> norm_num [f, g] at *
  have least := (best_neighbors f g (by decide : 1 < 3) (mono _ (.inl rfl)) (mono _ (.inr rfl))
    (by norm_num [f, g]) (by norm_num [f, g])).1
  constructor
  · norm_num [gap, f, g] at least ⊢; exact least
  · norm_num [gap, f, g]

-- The returned allocation cuts at 1 and gives the left piece to the first player (not to
-- the player with left value 1/10). This checks the node and orientation, not just the optimum.
example : selectCut f g 3 = (1, true) := by
  have depth : Nat.clog 2 3 = 2 := by decide
  norm_num [selectCut, bracket, depth, f, g, gap]

-- A zero cell mass for the second player and a crossing for the first give an exact cut,
-- even though the first player's cell mass is positive.
example : gap (3 / 4) (1 / 4) = 0 ∧ gap (1 / 4) (1 / 4) = 1 / 2 := by norm_num [gap]

-- Uniform length has no envy at the middle node of an even grid, unlike an odd grid.
example (m : ℕ) (hm : 0 < m) : gap ((m : ℝ) / (2 * m)) ((m : ℝ) / (2 * m)) = 0 := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  have eq : (m : ℝ) / (2 * m) = 1 / 2 := by field_simp
  rw [eq]; norm_num [gap]

end MathlibExtTest.GameTheory.FairDivision.GridCake
