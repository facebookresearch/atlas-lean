/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BalancedRoster
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Combinatorics

open MathlibExt.Combinatorics Finset

private def alternating (t : ℕ) : ℕ := if t % 2 = 0 then 1 else 3

-- Four assignments per two columns and six rows: every solution has exactly
-- the multiples of six as common periods, not just multiples of the demand period.
example : (∃ a : Fin 6 → ℕ → ℕ, BalancedRoster alternating a) ∧
    ∀ a : Fin 6 → ℕ → ℕ, BalancedRoster alternating a → ∀ p : ℕ,
      ((∀ i t, a i (t + p) = a i t) ↔ 6 ∣ p) := by
  have hd (t : ℕ) : alternating (t + 2) = alternating t := by
    unfold alternating
    rw [show (t + 2) % 2 = t % 2 by omega]
  have ht : ∑ k ∈ range 2, alternating k = 4 := by norm_num [sum_range_succ, alternating]
  refine ⟨exists_balanced_roster (by decide) (fun t => by unfold alternating; split <;> decide), ?_⟩
  intro a ha p
  by_cases h : p % 2 = 0
  · obtain ⟨q, rfl⟩ : ∃ q, p = q * 2 := ⟨p / 2, by omega⟩
    rw [balanced_roster_repetition_iff (by decide) ha hd, ht]
    change 3 ∣ q ↔ 6 ∣ q * 2
    omega
  · rw [balanced_roster_period_iff (by decide) ha]
    have diff : alternating (0 + p) ≠ alternating 0 := by simp [alternating, h]
    exact iff_of_false (fun he => diff (he.1 0)) (by omega)

-- Full and empty columns are both allowed. Each row has the demand period
-- immediately because each block has exactly as many units as there are rows.
example (m : ℕ) (hm : 0 < m) : ∃ a : Fin m → ℕ → ℕ,
    BalancedRoster (fun t => if t % 2 = 0 then m else 0) a ∧
    ∀ i t, a i (t + 2) = a i t := by
  let d (t : ℕ) := if t % 2 = 0 then m else 0
  obtain ⟨a, ha⟩ := exists_balanced_roster hm (d := d) (by intro t; unfold d; split <;> omega)
  refine ⟨a, ha, (balanced_roster_period_iff hm ha 2).2 ⟨?_, ?_⟩⟩
  · intro t
    unfold d
    rw [show (t + 2) % 2 = t % 2 by omega]
  · simp [sum_range_succ, d]

end MathlibExtTest.Combinatorics
