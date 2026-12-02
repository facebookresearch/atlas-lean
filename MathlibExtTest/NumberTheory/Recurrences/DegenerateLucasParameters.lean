/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.DegenerateLucasParameters
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.LucasSequence

open MetaMathlibExt

-- With both roots zero the sequence formula still starts at n = 1: U₁ = 0^0 = 1.
example (u v : ℕ → ℤ) (hu : IsLucasSequenceFirstKind 0 0 u) (hv0 : v 0 = 2) (hv1 : v 1 = 0)
    (hv : ∀ n, v (n + 2) = 0) :
    ∀ n : ℕ, 1 ≤ n → u n = (0 : ℤ) ^ (n - 1) ∧ v n = (0 : ℤ) ^ n := by
  have h := lucas_degenerate_cases 0 0 0 0 (by norm_num) (by norm_num) u v hu hv0 hv1
    (by simpa using hv) (Or.inl rfl)
  rcases h with ⟨_, _, h⟩ | ⟨M, hM, h⟩
  · exact h
  · rcases h with h | h | h | h | h
    · exact (hM (by omega)).elim
    · exact (hM h.2.2.1.symm).elim
    · exact (hM h.2.1.symm).elim
    · exact (hM (by omega)).elim
    · exact (hM (by omega)).elim

-- Opposite roots 2 and -2 give P = 0 and Q = -4. The parameter in the order-two case is negative.
example : ∃ M : ℤ, M < 0 ∧ (2 : ℂ) / (-2) = -1 ∧ (-4 : ℤ) = M ∧ 16 = -4 * M := by
  let L : LucasSequenceParams := ⟨0, -4, by decide⟩
  have hdeg : IsOfFinOrder ((2 : ℂ) / (-2)) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by norm_num⟩
  have h := lucas_degenerate_cases 0 (-4) 2 (-2) (by norm_num) (by norm_num)
    (lucasU L) (lucasV L) ⟨rfl, rfl, fun _ => rfl⟩ rfl rfl (fun _ => rfl) (Or.inr hdeg)
  rcases h with h | ⟨M, hM, h⟩
  · norm_num at h
  · rcases h with h | h | h | h | h
    · norm_num at h
    · obtain ⟨hz, _, hq, hD⟩ := h
      exact ⟨M, by omega, hz, hq, by simpa using hD⟩
    · exact (hM h.2.1.symm).elim
    · exact (hM (by omega)).elim
    · exact (hM (by omega)).elim
