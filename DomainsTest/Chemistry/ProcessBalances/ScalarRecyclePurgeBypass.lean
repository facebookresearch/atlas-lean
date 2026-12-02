/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ProcessBalances.ScalarRecyclePurgeBypass
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Regression tests for steady recycle, purge and bypass balances -/

open scoped BigOperators

namespace Domains.Chemistry.ProcessBalances

-- No recycle; and a nonsingular recycle whose unique flow is twice the feed.
example (f : ℝ) : (f = 4 + 0 * f ↔ f = 4) ∧ (f = 4 + (1 / 2) * f ↔ f = 8) := by
  constructor <;> constructor <;> intro h <;> linarith

-- Full recycle: positive fresh feed has no real solution, but zero feed allows any flow.
example : ¬ ∃ f : ℝ, f = 4 + 1 * f := by
  rintro ⟨f, h⟩
  linarith

example (f : ℝ) : f = 0 + 1 * f := by simp

-- Half purge with fresh inert feed 6; all three balances hold at the stated flows.
example : (6 : ℝ) - 6 = 0 ∧ (6 : ℝ) = (1 / 2) * 12 ∧ (6 : ℝ) = (1 - 1 / 2) * 12 := by
  norm_num

-- A full purge returns nothing; a positive purge of zero inert feed has zero loop flow.
example (f : ℝ) : ((1 - 1) * f = 0) ∧ ((1 / 2) * f = 0 ↔ f = 0) := by
  constructor
  · norm_num
  · constructor <;> intro h <;> linarith

-- Half of an eight-unit feed gives four units of the first species. The unit returns
-- two units of the second species, not four: the mixture weights are `2/3` and `1/3`.
example :
    let feed : Fin 2 → ℝ := ![8, 0]
    let unitOut : Fin 2 → ℝ := ![0, 2]
    let bypass (s : Fin 2) := (1 / 2) * feed s
    let total (q : Fin 2 → ℝ) := ∑ s, q s
    let mixed (s : Fin 2) := bypass s + unitOut s
    total mixed = 6 ∧ total bypass / total mixed = 2 / 3 ∧
    total unitOut / total mixed = 1 / 3 ∧
    ∀ s, mixed s / total mixed = (![2 / 3, 1 / 3] : Fin 2 → ℝ) s := by
  dsimp only
  refine ⟨by norm_num [Fin.sum_univ_two], by norm_num [Fin.sum_univ_two],
    by norm_num [Fin.sum_univ_two], ?_⟩
  intro s
  fin_cases s <;> norm_num [Fin.sum_univ_two]

-- A zero bypass is filtered out; if the unit outlet is zero too, the mixer has zero total.
example :
    (Finset.univ.filter (fun i : Fin 2 => 0 < (![0, 2] : Fin 2 → ℝ) i)) = {1} ∧
    ¬ 0 < ∑ _i : Fin 2, (0 : ℝ) := by
  constructor
  · ext i
    fin_cases i <;> norm_num
  · simp

-- Client: solve for the pre-split flow, purge, and return in a full purge.
example (f purge returned : ℝ) (h : 6 - purge = 0) (hp : purge = 1 * f)
    (hr : returned = (1 - 1) * f) : f = 6 ∧ purge = 6 ∧ returned = 0 := by
  simpa using scalar_recycle_purge_bypass.{0}.2.2.1 6 1 f purge returned
    (by norm_num) (by norm_num) le_rfl h hp hr

end Domains.Chemistry.ProcessBalances
