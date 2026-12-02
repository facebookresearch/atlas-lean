/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.KaprekarMaximalPeriod
import Mathlib.Dynamics.PeriodicPts.Lemmas

open Function MetaMathlibExt

example : kaprekarFourDigitStep 5 (3, 1) = (3, 1) := kaprekarFourDigitStep_five_fixed

example : (3, 1) ∈ kaprekarFourDigitStates 7 ∧ (7, 1) ∉ kaprekarFourDigitStates 7 := by
  norm_num [mem_fourDigitStates]

example : ¬ ∃ d ∈ kaprekarFourDigitStates 5, minimalPeriod (kaprekarFourDigitStep 5) d = 2 := by
  intro h
  have hbase := ((kaprekar_minimalPeriod_le_and_eq_iff 5 (by decide) (by decide)).2.mp h).1
  omega

example : ∃ d ∈ kaprekarFourDigitStates 7, minimalPeriod (kaprekarFourDigitStep 7) d = 3 :=
  (kaprekar_minimalPeriod_le_and_eq_iff 7 (by decide) (by decide)).2.mpr
    ⟨by decide, by decide, projectiveOrderTwo_examples.1⟩

example : ¬ ∃ d ∈ kaprekarFourDigitStates 17, minimalPeriod (kaprekarFourDigitStep 17) d = 8 := by
  intro h
  have horder := ((kaprekar_minimalPeriod_le_and_eq_iff 17 (by decide) (by decide)).2.mp h).2.2
  have hfour := projectiveOrderTwo_examples.2.2.2
  omega

private theorem cycle_period_three {α : Type*} {f : α → α} {x y z : α}
    (hxy : f x = y) (hyz : f y = z) (hzx : f z = x) (hne : x ≠ y) : minimalPeriod f x = 3 := by
  have hp : IsPeriodicPt f 3 x := by
    change f^[3] x = x
    simp [iterate_succ_apply', hxy, hyz, hzx]
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (isPeriodicPt_iff_minimalPeriod_dvd.mp hp)
    with h | h
  · exact (hne (hxy ▸ (minimalPeriod_eq_one_iff_isFixedPt.mp h).eq.symm)).elim
  · exact h

-- The three exhibited points form a 3-cycle; the odd-coordinate restriction excludes all others.
private theorem base_seven_period_three :
    ((kaprekarFourDigitStates 7).filter fun d =>
      minimalPeriod (kaprekarFourDigitStep 7) d = 3) = {(3, 1), (5, 1), (5, 3)} := by
  classical
  obtain ⟨-, -, -, h₁, h₂, h₃⟩ := kaprekarFourDigitStep_examples
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, h⟩
    have hp : (a, b) ∈ periodicPts (kaprekarFourDigitStep 7) :=
      minimalPeriod_pos_iff_mem_periodicPts.mp (h ▸ Nat.zero_lt_succ _)
    obtain ⟨⟨ha, ha', -⟩, hab, hb, ⟨i, hi⟩, ⟨j, hj⟩⟩ :=
      kaprekar_periodic_state_strict_odd (by decide) (by decide) hs hp
    simp only [Prod.mk.injEq] at *
    omega
  · rintro (h | h | h) <;> cases h
    · exact ⟨mem_fourDigitStates.mpr (by decide),
        cycle_period_three h₁ h₂ h₃ (by decide)⟩
    · exact ⟨mem_fourDigitStates.mpr (by decide),
        cycle_period_three h₂ h₃ h₁ (by decide)⟩
    · exact ⟨mem_fourDigitStates.mpr (by decide),
        cycle_period_three h₃ h₁ h₂ (by decide)⟩

example :
    ((kaprekarFourDigitStates 7).filter fun d =>
      minimalPeriod (kaprekarFourDigitStep 7) d = 3).card = 3 := by
  classical
  rw [base_seven_period_three]
  decide

-- Modulo 13 the projective order is six, but doubling three times swaps [1] and [8].
example : projectiveOrderTwo 13 = 6 :=
  projectiveOrderTwo_eq_of (by decide) (by decide) (by decide)

example :
    let D : Finset (Finset (ZMod 13)) → Finset (Finset (ZMod 13)) :=
      fun T => T.image fun C => C.image (· * 2)
    let S : Finset (Finset (ZMod 13)) := {{1, -1}, {8, -8}}
    ¬ IsPeriodicPt D 1 S ∧ IsPeriodicPt D 3 S := by
  decide

example :
    ((kaprekarFourDigitStates 7).filter fun d =>
      minimalPeriod (kaprekarFourDigitStep 7) d = 3).card = 3 := by
  exact kaprekar_card_maximal_cycles 7 (by decide) (by decide)
    ⟨(3, 1), mem_fourDigitStates.mpr (by decide),
      cycle_period_three kaprekarFourDigitStep_examples.2.2.2.1
        kaprekarFourDigitStep_examples.2.2.2.2.1
        kaprekarFourDigitStep_examples.2.2.2.2.2 (by decide)⟩
