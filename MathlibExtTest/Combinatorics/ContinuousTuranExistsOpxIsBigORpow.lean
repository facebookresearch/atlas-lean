/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranExistsOpxIsBigORpow
import Mathlib.Tactic.Linarith

/-!
# Tests for power saving of continuous Turán numbers

The theorem covers empty and singleton patterns, an irregular three-column grid,
a four-column grid, and a sparse pattern with four distinct columns.
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranExistsOpxIsBigORpow

open MetaMathlibExt

example : ∃ ε : ℝ, 0 < ε ∧
    (fun n : ℕ => opx n ∅) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 - ε)) :=
  exists_opx_isBigO_rpow Set.finite_empty

example : ∃ ε : ℝ, 0 < ε ∧
    (fun n : ℕ => opx n {(3 / 2, -7)}) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 - ε)) :=
  exists_opx_isBigO_rpow (Set.finite_singleton _)

example : ∃ ε : ℝ, 0 < ε ∧
    (fun n : ℕ => opx n (({-3, 0, 4} : Set ℝ) ×ˢ ({0, 1, 7, 9} : Set ℝ)))
      =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (2 - ε)) :=
  exists_opx_isBigO_rpow (by apply Set.Finite.prod <;> simp)

example : ∃ a : ℝ, a < 2 ∧
    (fun n : ℕ => opx n (({-3, 0, 4, 11} : Set ℝ) ×ˢ ({-2, 1, 7, 9} : Set ℝ)))
      =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ a) := by
  obtain ⟨ε, hε, hbound⟩ := exists_opx_isBigO_rpow
    (P := ({-3, 0, 4, 11} : Set ℝ) ×ˢ ({-2, 1, 7, 9} : Set ℝ))
    (by apply Set.Finite.prod <;> simp)
  exact ⟨2 - ε, by linarith, hbound⟩

example : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
    opx n {(-3, -2), (-3, 7), (0, 1), (4, -2), (4, 9), (11, 1), (11, 9)} ≤
      C * (n : ℝ) ^ (2 - ε) := by
  obtain ⟨ε, hε, hbound⟩ := exists_opx_isBigO_rpow
    (P := {(-3, -2), (-3, 7), (0, 1), (4, -2), (4, 9), (11, 1), (11, 9)}) (by simp)
  obtain ⟨C, hC, hCn⟩ := hbound.exists_pos
  refine ⟨ε, C, hε, hC, ?_⟩
  filter_upwards [hCn.bound] with n hn
  simpa only [Real.norm_of_nonneg (opx_nonneg _ _),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (2 - ε))] using hn

end MathlibExtTest.Combinatorics.ContinuousTuranExistsOpxIsBigORpow
