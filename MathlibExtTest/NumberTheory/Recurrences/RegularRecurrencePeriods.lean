/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.RegularRecurrencePeriods

/-! # Two different regular seeds for the same recurrence modulo nine -/

open MetaMathlibExt

private def u (n : ℕ) : ℤ := (n % 2 : ℕ)
private def v (n : ℕ) : ℤ := 1 - u n

example : recurrencePeriodMod u 9 = recurrencePeriodMod v 9 ∧
    recurrenceRestrictedPeriodMod u 9 = recurrenceRestrictedPeriodMod v 9 := by
  have hu (n : ℕ) : u (n + 2) = 0 * u (n + 1) + 1 * u n := by simp [u, Nat.add_mod]
  have hv (n : ℕ) : v (n + 2) = 0 * v (n + 1) + 1 * v n := by simp [v, hu]
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact recurrencePeriodMod_eq_of_isRegularMod hu hv (p := 3) (e := 2) (by decide)
    (by decide) (by unfold IsRegularMod; decide) (by unfold IsRegularMod; decide)

-- The shift by one is not even a restricted period: u(0)=0 cannot be sent to u(1)=1.
example : ¬ ∃ M : ℤ, ∀ n, u (n + 1) ≡ M * u n [ZMOD 9] := by
  rintro ⟨M, h⟩
  have h₀ := h 0
  have hbad : (1 : ℤ) ≡ 0 [ZMOD 9] := by simpa [u] using h₀
  exact (by decide : ¬ (1 : ℤ) ≡ 0 [ZMOD 9]) hbad
