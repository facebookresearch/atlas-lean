/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import OpenConjectures.NumberTheory.ErdosMoserEquation.Statement
import Mathlib.Algebra.BigOperators.Intervals

/-! External source interfaces and concrete boundary checks. -/

namespace OpenConjecturesTest.ErdosMoserEquation

open OpenConjectures.NumberTheory.ErdosMoserEquation

/-- Both positivity guards and the unique positive solution occur in the imported interface. -/
theorem source_interface : conjecture ↔
    ∀ k m : ℕ, 0 < k ∧ 0 < m ∧ powerSum k m = m ^ k → (k, m) = (1, 3) := by
  constructor
  · intro h k m hk
    obtain ⟨hk1, hm3⟩ := h k m hk.1 hk.2.1 hk.2.2
    simp [hk1, hm3]
  · intro h k m hk hm he
    have hp := h k m ⟨hk, hm, he⟩
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

example : powerSum 1 3 = 3 ^ 1 := by decide
example : powerSum 2 3 = 5 := by decide
example : powerSum 7 1 = 0 := by decide
example : powerSum 0 2 = 2 ^ 0 := by decide
example : powerSum 2 0 = 0 ^ 2 := by decide

/-- Dropping exponent positivity admits the excluded solution (0,2). -/
theorem exponent_guard : ¬ (∀ k m : ℕ,
    0 < m → powerSum k m = m ^ k → k = 1 ∧ m = 3) := by
  intro h
  have he := (h 0 2 (by decide) (by decide)).1
  omega

/-- Dropping base positivity admits the excluded solution (2,0). -/
theorem base_guard : ¬ (∀ k m : ℕ,
    0 < k → powerSum k m = m ^ k → k = 1 ∧ m = 3) := by
  intro h
  have he := (h 2 0 (by decide) (by decide)).1
  omega

/-- Match the source's sum over j=1,…,m by a zero-based range with an index shift. -/
theorem source_sum (k m : ℕ) : powerSum k (m + 1) = ∑ j ∈ Finset.range m, (j + 1) ^ k := by
  simpa only [powerSum, Nat.zero_add, Nat.Ico_zero_eq_range] using
    (Finset.sum_Ico_add' (fun j : ℕ => j ^ k) 0 m 1).symm

end OpenConjecturesTest.ErdosMoserEquation
