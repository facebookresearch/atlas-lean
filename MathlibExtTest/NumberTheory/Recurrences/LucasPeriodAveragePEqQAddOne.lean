/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage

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
