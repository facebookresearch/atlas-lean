/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModTwoPowIff
import MathlibExt.NumberTheory.LucasSequence

/-!
# Tests for uniform distribution modulo powers of two

The Lucas recurrence with coefficients `2` and `3` exercises uniform distribution, necessity,
and all period conclusions for every exponent at least two. Further nonconstant recurrences
exercise failures of the discriminant, coefficient, initial-parity, and regularity conditions.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 2.3 (iv) (`integers-2025-A1-thm-2-3`).
-/

namespace MathlibExtTest.NumberTheory.VelezUniformDistributionUniformlyDistributedModTwoPowIff

open MetaMathlibExt

private def positiveParams : LucasSequenceParams := ⟨2, -3, by decide⟩

private theorem positive_recurrence (n : ℕ) :
    lucasU positiveParams (n + 2) =
      2 * lucasU positiveParams (n + 1) + 3 * lucasU positiveParams n := by
  simpa [positiveParams, sub_eq_add_neg] using lucasU_add_two positiveParams n

private theorem positive_uniform (e : ℕ) (he : 2 ≤ e) :
    IsUniformlyDistributedMod (lucasU positiveParams) (2 ^ e) := by
  apply (uniformlyDistributedMod_two_pow_iff positive_recurrence he (by decide)).1.mpr
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  change ¬ (2 : ℤ) ∣ lucasU positiveParams 0 * lucasU positiveParams 2 -
    lucasU positiveParams 1 ^ 2
  decide

example (e : ℕ) (he : 2 ≤ e) :
    recurrenceRestrictedPeriodMod (lucasU positiveParams) (2 ^ e) = 2 ^ e ∧
      recurrencePeriodMod (lucasU positiveParams) 2 / 2 = 1 ∧
      recurrencePeriodMod (lucasU positiveParams) (2 ^ e) = 2 ^ e :=
  (uniformlyDistributedMod_two_pow_iff positive_recurrence he (by decide)).2
    (positive_uniform e he)

example : IsRegularMod (lucasU positiveParams) 2 :=
  ((uniformlyDistributedMod_two_pow_iff positive_recurrence (by decide : 2 ≤ 3)
    (by decide)).1.mp (positive_uniform 3 (by decide))).2.2.2.2

private def wrongAParams : LucasSequenceParams := ⟨0, -3, by decide⟩

example : ¬ IsUniformlyDistributedMod (lucasU wrongAParams) 8 := by
  have hw (n : ℕ) : lucasU wrongAParams (n + 2) =
      0 * lucasU wrongAParams (n + 1) + 3 * lucasU wrongAParams n := by
    simpa [wrongAParams, sub_eq_add_neg] using lucasU_add_two wrongAParams n
  intro hud
  have ha := ((uniformlyDistributedMod_two_pow_iff hw (by decide : 2 ≤ 3)
    (by decide)).1.mp hud).2.1
  exact (by decide : ¬ (0 : ℤ) ≡ 2 [ZMOD 4]) ha

private def wrongBParams : LucasSequenceParams := ⟨2, -1, by decide⟩

example : ¬ IsUniformlyDistributedMod (lucasU wrongBParams) 8 := by
  have hw (n : ℕ) : lucasU wrongBParams (n + 2) =
      2 * lucasU wrongBParams (n + 1) + 1 * lucasU wrongBParams n := by
    simpa [wrongBParams, sub_eq_add_neg] using lucasU_add_two wrongBParams n
  intro hud
  have hb := ((uniformlyDistributedMod_two_pow_iff hw (by decide : 2 ≤ 3)
    (by decide)).1.mp hud).2.2.1
  exact (by decide : ¬ (1 : ℤ) ≡ 3 [ZMOD 4]) hb

private def oddAParams : LucasSequenceParams := ⟨1, -3, by decide⟩

example : ¬ IsUniformlyDistributedMod (lucasU oddAParams) 8 := by
  have hw (n : ℕ) : lucasU oddAParams (n + 2) =
      1 * lucasU oddAParams (n + 1) + 3 * lucasU oddAParams n := by
    simpa [oddAParams, sub_eq_add_neg] using lucasU_add_two oddAParams n
  intro hud
  have hD := ((uniformlyDistributedMod_two_pow_iff hw (by decide : 2 ≤ 3)
    (by decide)).1.mp hud).1
  exact (by decide : ¬ (2 : ℤ) ∣ (1 : ℤ) ^ 2 + 4 * 3) hD

private theorem geometric_recurrence (n : ℕ) :
    (3 : ℤ) ^ (n + 2) = 2 * 3 ^ (n + 1) + 3 * 3 ^ n := by
  simp only [pow_succ]
  ring

example : ¬ IsUniformlyDistributedMod (fun n => (3 : ℤ) ^ n) 8 := by
  intro hud
  have hi := ((uniformlyDistributedMod_two_pow_iff geometric_recurrence
    (by decide : 2 ≤ 3) (by decide)).1.mp hud).2.2.2.1
  exact hi (by decide)

example : ¬ IsUniformlyDistributedMod (fun n => (3 : ℤ) ^ n) 16 := by
  intro hud
  have hr := ((uniformlyDistributedMod_two_pow_iff geometric_recurrence
    (by decide : 2 ≤ 4) (by decide)).1.mp hud).2.2.2.2
  have hir : ¬ IsRegularMod (fun n => (3 : ℤ) ^ n) 2 := by
    change ¬ ¬ (2 : ℤ) ∣ (3 : ℤ) ^ 0 * 3 ^ 2 - (3 ^ 1) ^ 2
    decide
  exact hir hr

end MathlibExtTest.NumberTheory.VelezUniformDistributionUniformlyDistributedModTwoPowIff
