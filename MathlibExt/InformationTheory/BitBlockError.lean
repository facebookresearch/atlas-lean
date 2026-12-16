/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

namespace InformationTheory

/-- **Bit and block error rates.** For any joint law of a transmitted $k$-bit word and its
estimate, with $k>0$, the average probability of a coordinate error equals the expected
Hamming distance divided by $k$. It is at most the probability of a block error, which in
turn is at most $k$ times the average bit error probability. No independence of the bit
errors is required.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of 16 August 2024,
§19.6, equation (19.33) and Theorem 19.18, p. 389, for the joint law induced by a code.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bitErrorRate_le_blockErrorRate {k : ℕ} (hk : 0 < k)
    (p : PMF ((Fin k → Bool) × (Fin k → Bool))) :
    let B := (∑ i : Fin k, ∑ w, if w.1 i ≠ w.2 i then (p w).toReal else 0) / k
    let E := ∑ w, if w.1 ≠ w.2 then (p w).toReal else 0
    B = (∑ w, (p w).toReal * hammingDist w.1 w.2) / k ∧ B ≤ E ∧ E ≤ k * B := by
  classical
  dsimp only
  let D (w : (Fin k → Bool) × (Fin k → Bool)) := hammingDist w.1 w.2
  have heq : (∑ i : Fin k, ∑ w, if w.1 i ≠ w.2 i then (p w).toReal else 0) =
      ∑ w, (p w).toReal * D w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [D, hammingDist, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [heq]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨rfl, (div_le_iff₀ hk').mpr ?_, ?_⟩
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro w _
    by_cases h : w.1 = w.2
    · simp [D, h]
    · simp only [h, ne_eq, not_false_eq_true, ite_true]
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      exact_mod_cast (hammingDist_le_card_fintype (x := w.1) (y := w.2)).trans_eq
        (Fintype.card_fin k)
  · rw [mul_comm (k : ℝ), div_mul_cancel₀ _ hk'.ne']
    apply Finset.sum_le_sum
    intro w _
    by_cases h : w.1 = w.2
    · simp [D, h]
    · simp only [h, ne_eq, not_false_eq_true, ite_true]
      apply le_mul_of_one_le_right ENNReal.toReal_nonneg
      exact_mod_cast (Nat.succ_le_of_lt (hammingDist_pos.mpr h))

end InformationTheory
