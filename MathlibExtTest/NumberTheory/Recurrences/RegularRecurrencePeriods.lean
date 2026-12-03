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

private def powersOfTwo (n : ℕ) : ℤ := 2 ^ n

-- Modulo three the sequence alternates: the ordinary period is two; multiplying by two
-- advances it by a single step.
example : recurrencePeriodMod powersOfTwo 3 = 2 := by
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by decide, fun n => ?_⟩
    simpa only [powersOfTwo, pow_add, mul_one] using
      (show (2 : ℤ) ^ 2 ≡ 1 [ZMOD (3 : ℕ)] by decide).mul_left ((2 : ℤ) ^ n)
  · rintro k ⟨hk, hshift⟩
    by_contra! hsmall
    have heq : k = 1 := by omega
    subst k
    exact (by decide : ¬ powersOfTwo (0 + 1) ≡ powersOfTwo 0 [ZMOD 3]) (hshift 0)

example : recurrenceRestrictedPeriodMod powersOfTwo 3 = 1 := by
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by decide, 2, ⟨-1, 1, by decide⟩, fun n => ?_⟩
    simp only [powersOfTwo, pow_succ', Int.ModEq.refl]
  · exact fun _ hk => hk.1

private theorem even_after_zero {k : ℕ} (hk : 0 < k) : (2 : ℤ) ∣ powersOfTwo k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  exact ⟨2 ^ j, pow_succ' (2 : ℤ) j⟩

-- Modulo two, the initial odd term never recurs, even up to an invertible multiplier.
example : recurrencePeriodMod powersOfTwo 2 = 0 := by
  unfold recurrencePeriodMod
  rw [show {k | 0 < k ∧ ∀ n : ℕ, powersOfTwo (n + k) ≡ powersOfTwo n [ZMOD (2 : ℕ)]} = ∅ by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro k ⟨hk, h⟩
    have h1 : powersOfTwo k ≡ 1 [ZMOD 2] := by simpa [powersOfTwo] using h 0
    exact (by decide : ¬ (0 : ℤ) ≡ 1 [ZMOD 2]) ((even_after_zero hk).modEq_zero_int.symm.trans h1)]
  exact Nat.sInf_empty

example : recurrenceRestrictedPeriodMod powersOfTwo 2 = 0 := by
  unfold recurrenceRestrictedPeriodMod
  rw [show {k | 0 < k ∧ ∃ M : ℤ, IsCoprime M (2 : ℕ) ∧
      ∀ n : ℕ, powersOfTwo (n + k) ≡ M * powersOfTwo n [ZMOD (2 : ℕ)]} = ∅ by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro k ⟨hk, M, hcop, h⟩
    have hM : powersOfTwo k ≡ M [ZMOD 2] := by simpa [powersOfTwo] using h 0
    have heven : (2 : ℤ) ∣ M := Int.modEq_zero_iff_dvd.mp
      (hM.symm.trans (even_after_zero hk).modEq_zero_int)
    obtain ⟨u, v, huv⟩ := hcop
    change u * M + v * (2 : ℤ) = 1 at huv
    have := dvd_add (dvd_mul_of_dvd_right heven u) (dvd_mul_left (2 : ℤ) v)
    rw [huv] at this
    exact (by decide : ¬ (2 : ℤ) ∣ 1) this]
  exact Nat.sInf_empty
