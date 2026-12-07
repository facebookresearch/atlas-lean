/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageSignedGeometric
import Mathlib.Tactic.IntervalCases

open MetaMathlibExt

private def params : LucasSequenceParams where
  p := 4
  q := 3
  q_ne_zero := by decide

-- Read the literal fixture's projections here; the computations below use only 4 and 3.
private theorem params_fields : params.p = 4 ∧ params.q = 3 := by
  with_unfolding_all exact ⟨rfl, rfl⟩

private theorem terms : lucasU params 2 = 4 ∧ lucasU params 3 = 13 := by
  have h₂ : lucasU params 2 = 4 := by
    rw [lucasU_add_two params 0, lucasU_one, lucasU_zero, params_fields.1, params_fields.2]
    decide
  refine ⟨h₂, ?_⟩
  rw [lucasU_add_two params 1, h₂, lucasU_one, params_fields.1, params_fields.2]
  decide

private theorem coprime_modulus : IsCoprime (2 : ℤ) params.q := by
  rw [params_fields.2]
  exact ⟨-1, 1, by decide⟩

-- Compute the discriminant, the two recurrence identities, and the congruence using
-- U₂ = 4 and U₃ = 13, computed by the second-order recurrence instead of the new theorem.
example : params.p ^ 2 - 4 * params.q = 4 ∧
    (params.q - 1) * lucasU params 2 = params.q ^ 2 - 1 ∧
    lucasU params 3 = params.q * lucasU params 2 + 1 ∧
    lucasU params 3 ≡ 1 [ZMOD params.q] := by
  rw [terms.1, terms.2, params_fields.1, params_fields.2]
  decide

-- The residues modulo 2 are 0, 1, 0, 1. Index 1 is not a return of either kind;
-- index 2 returns the pair and has an invertible next term. Compute both periods separately.
example : lucasUPeriod params 2 = 2 ∧ lucasURestrictedPeriod params 2 = 2 := by
  obtain ⟨hπpos, hρpos, hπ, hρ⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params 2 (by decide) coprime_modulus _
      (lucasU_add_two params)
  have hπle : lucasUPeriod params 2 ≤ 2 := by
    apply Nat.le_of_dvd (by decide : 0 < 2)
    apply (lucasUPeriod_dvd_iff params 2 2).mpr
    rw [terms.1, terms.2]
    decide
  have hρle : lucasURestrictedPeriod params 2 ≤ 2 := by
    apply lucasURestrictedPeriod_le_of_return params 2 2 (by decide)
    · rw [terms.1]
      decide
    · rw [terms.2]
      exact ⟨1, -6, by decide⟩
  have no_return : ¬ ((2 : ℕ) : ℤ) ∣ lucasU params 1 := by
    rw [lucasU_one]
    decide
  have hπne : lucasUPeriod params 2 ≠ 1 := by
    intro h
    apply no_return
    simpa only [h, Nat.zero_add, lucasU_zero, Int.modEq_zero_iff_dvd] using hπ 0
  have hρne : lucasURestrictedPeriod params 2 ≠ 1 := by
    intro h
    apply no_return
    simpa only [h, Nat.zero_add, lucasU_zero, mul_zero, Int.modEq_zero_iff_dvd] using hρ 0
  omega

example (hnd : IsNondegenerateLucasPair params.p params.q) :
    lucasUPeriod params 2 = lucasURestrictedPeriod params 2 := by
  have hp : params.p = params.q + 1 := by
    rw [params_fields.1, params_fields.2]
    decide
  have hq1 : params.q ≠ 1 := by
    rw [params_fields.2]
    decide
  have hq2 : params.q ≠ -1 := by
    rw [params_fields.2]
    decide
  exact (lucasUPeriod_eq_restricted_of_p_eq_q_add_one params hp hq1 hq2 hnd).2.2.2.2
    2 (by decide) coprime_modulus

namespace MetaMathlibExt

private def signedGeometric : LucasSequenceParams := ⟨-4, 3, by decide⟩

private theorem signedGeometric_values :
    lucasU signedGeometric 2 = -4 ∧ lucasU signedGeometric 3 = 13 ∧
    lucasU signedGeometric 4 = -40 ∧ lucasU signedGeometric 5 = 121 ∧
    lucasU signedGeometric 6 = -364 ∧ lucasU signedGeometric 7 = 1093 := by
  have h₂ : lucasU signedGeometric 2 = -4 := by
    rw [lucasU_add_two signedGeometric 0, lucasU_zero, lucasU_one]
    decide
  have h₃ : lucasU signedGeometric 3 = 13 := by
    rw [lucasU_add_two signedGeometric 1, h₂, lucasU_one]; decide
  have h₄ : lucasU signedGeometric 4 = -40 := by
    rw [lucasU_add_two signedGeometric 2, h₃, h₂]; decide
  have h₅ : lucasU signedGeometric 5 = 121 := by
    rw [lucasU_add_two signedGeometric 3, h₄, h₃]; decide
  have h₆ : lucasU signedGeometric 6 = -364 := by
    rw [lucasU_add_two signedGeometric 4, h₅, h₄]; decide
  have h₇ : lucasU signedGeometric 7 = 1093 := by
    rw [lucasU_add_two signedGeometric 5, h₆, h₅]; decide
  exact ⟨h₂, h₃, h₄, h₅, h₆, h₇⟩

-- The discriminant is 4. The values -4 and 13 test the signs of both identities.
example : signedGeometric.p ^ 2 - 4 * signedGeometric.q = (signedGeometric.q - 1) ^ 2 ∧
    (1 - signedGeometric.q) * lucasU signedGeometric 2 = (-signedGeometric.q) ^ 2 - (-1) ^ 2 ∧
    lucasU signedGeometric 3 = -signedGeometric.q * lucasU signedGeometric 2 + (-1) ^ 2 := by
  rw [signedGeometric_values.1, signedGeometric_values.2.1]
  decide

-- Modulo 2 the first positive zero is at 2, with next residue 1.
example : lucasURestrictedPeriod signedGeometric 2 = 2 ∧
    lucasUPeriod signedGeometric 2 = 2 ∧ lucasU signedGeometric 3 ≡ 1 [ZMOD 2] := by
  obtain ⟨h₂, h₃, -⟩ := signedGeometric_values
  have hc : IsCoprime (2 : ℤ) signedGeometric.q := ⟨-1, 1, by decide⟩
  obtain ⟨htpos, hrpos, ht, hr⟩ := lucasUPeriod_isPeriod_of_secondOrder signedGeometric 2
    (by decide) hc _ (lucasU_add_two signedGeometric)
  have hrle := lucasURestrictedPeriod_le_of_return signedGeometric 2 2 (by decide)
    (by rw [h₂]; decide) (by rw [h₃]; exact ⟨1, -6, by decide⟩)
  have htle := Nat.le_of_dvd (by decide : 0 < 2)
    ((lucasUPeriod_dvd_iff signedGeometric 2 2).mpr (by rw [h₂, h₃]; decide))
  have hrne : lucasURestrictedPeriod signedGeometric 2 ≠ 1 := by
    intro h
    have hz := hr 0
    rw [h, Nat.zero_add, lucasU_zero, mul_zero, lucasU_one] at hz
    exact (by decide : ¬ (1 : ℤ) ≡ 0 [ZMOD 2]) hz
  have htne : lucasUPeriod signedGeometric 2 ≠ 1 := by
    intro h
    have hz := ht 0
    rw [h, Nat.zero_add, lucasU_zero, lucasU_one] at hz
    exact (by decide : ¬ (1 : ℤ) ≡ 0 [ZMOD 2]) hz
  exact ⟨by omega, by omega, by rw [h₃]; decide⟩

private theorem signedGeometric_coprime_thirteen : IsCoprime (13 : ℤ) signedGeometric.q :=
  ⟨1, -4, by decide⟩

-- Modulo 13 the residues from index 0 to 7 are 0, 1, 9, 0, 12, 4, 0, 1.
-- The next residue at the first positive zero is -1, so the pair returns first at 6.
private theorem signedGeometric_period_thirteen : lucasURestrictedPeriod signedGeometric 13 = 3 ∧
    lucasUPeriod signedGeometric 13 = 6 ∧ lucasU signedGeometric 4 ≡ -1 [ZMOD 13] := by
  obtain ⟨h₂, h₃, h₄, h₅, h₆, h₇⟩ := signedGeometric_values
  obtain ⟨htpos, hrpos, ht, hr⟩ := lucasUPeriod_isPeriod_of_secondOrder signedGeometric 13
    (by decide) signedGeometric_coprime_thirteen _ (lucasU_add_two signedGeometric)
  have hrle := lucasURestrictedPeriod_le_of_return signedGeometric 13 3 (by decide)
    (by rw [h₃]; decide) (by rw [h₄]; exact ⟨-1, -3, by decide⟩)
  have hrzero : (13 : ℤ) ∣ lucasU signedGeometric (lucasURestrictedPeriod signedGeometric 13) := by
    simpa only [Nat.zero_add, lucasU_zero, mul_zero, Int.modEq_zero_iff_dvd, Nat.cast_ofNat]
      using hr 0
  have htle := Nat.le_of_dvd (by decide : 0 < 6)
    ((lucasUPeriod_dvd_iff signedGeometric 13 6).mpr (by rw [h₆, h₇]; decide))
  have htzero : lucasU signedGeometric (lucasUPeriod signedGeometric 13) ≡ 0 [ZMOD 13] := by
    simpa only [Nat.zero_add, lucasU_zero, Nat.cast_ofNat] using ht 0
  have htone : lucasU signedGeometric (lucasUPeriod signedGeometric 13 + 1) ≡ 1 [ZMOD 13] := by
    simpa only [Nat.add_comm 1, lucasU_one, Nat.cast_ofNat] using ht 1
  refine ⟨?_, ?_, by rw [h₄]; decide⟩
  · by_contra h
    have hlt : lucasURestrictedPeriod signedGeometric 13 ≤ 2 := by omega
    generalize lucasURestrictedPeriod signedGeometric 13 = t at hrpos hlt hrzero
    interval_cases t
    · rw [lucasU_one] at hrzero
      exact (by decide : ¬ (13 : ℤ) ∣ 1) hrzero
    · rw [h₂] at hrzero
      exact (by decide : ¬ (13 : ℤ) ∣ -4) hrzero
  · by_contra h
    have hlt : lucasUPeriod signedGeometric 13 ≤ 5 := by omega
    generalize lucasUPeriod signedGeometric 13 = t at htpos hlt htzero htone
    interval_cases t
    · rw [lucasU_one] at htzero
      exact (by decide : ¬ (1 : ℤ) ≡ 0 [ZMOD 13]) htzero
    · rw [h₂] at htzero
      exact (by decide : ¬ (-4 : ℤ) ≡ 0 [ZMOD 13]) htzero
    · rw [h₄] at htone
      exact (by decide : ¬ (-40 : ℤ) ≡ 1 [ZMOD 13]) htone
    · rw [h₄] at htzero
      exact (by decide : ¬ (-40 : ℤ) ≡ 0 [ZMOD 13]) htzero
    · rw [h₅] at htzero
      exact (by decide : ¬ (121 : ℤ) ≡ 0 [ZMOD 13]) htzero

example (hnd : IsNondegenerateLucasPair signedGeometric.p signedGeometric.q) :
    lucasUPeriod signedGeometric 13 = 2 * lucasURestrictedPeriod signedGeometric 13 := by
  have h := lucasUPeriod_of_p_eq_neg_q_sub_one signedGeometric
    (by decide) (by decide) (by decide) hnd
  have hr : Odd (lucasURestrictedPeriod signedGeometric 13) := by
    rw [signedGeometric_period_thirteen.1]; decide
  exact ((h.2.2.2 13 (by decide) signedGeometric_coprime_thirteen).2.1 (by decide) hr).1

end MetaMathlibExt
