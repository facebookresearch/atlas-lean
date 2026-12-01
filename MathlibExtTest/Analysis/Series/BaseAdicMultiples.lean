/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.BaseAdicMultiples
import Mathlib.Tactic.NormNum

/-!
# Tests for regrouping the multiples of a base
-/

namespace MetaMathlibExt.tsum_baseAdic_multiples_regroup

-- In the smallest base there is one residue, and the cofactor is odd.
example (c : ℕ → ℂ) (hc : Summable fun m : ℕ => c (2 * (m + 1))) :
    ∑' x : ℕ × ℕ, c ((2 * x.2 + 1) * 2 ^ (x.1 + 1)) = ∑' m : ℕ, c (2 * (m + 1)) := by
  simpa [Fin.sum_univ_one, Nat.mul_succ] using tsum_baseAdic_multiples_regroup 2 (by decide) c hc

-- In base four, 32 has cofactor two, which shares a prime factor with the base.
example :
    (∑' x : ℕ × ℕ, ∑ i : Fin 3,
      if (4 * (x.2 + 1) - (i + 1)) * 4 ^ (x.1 + 1) = 32 then (1 : ℂ) else 0) = 1 := by
  let c (n : ℕ) : ℂ := if n = 32 then 1 else 0
  have h (m : ℕ) : 4 * (m + 1) = 32 ↔ m = 7 := by omega
  have hc : HasSum (fun m : ℕ => c (4 * (m + 1))) 1 := by
    simpa only [c, h] using hasSum_ite_eq 7 (1 : ℂ)
  exact (tsum_baseAdic_multiples_regroup 4 (by decide) c hc.summable).trans hc.tsum_eq

end MetaMathlibExt.tsum_baseAdic_multiples_regroup

namespace MetaMathlibExt

private def spike (m : ℕ) : ℂ := if m = 32 then 1 else 0

private theorem lower_index_eq (x : ℕ × ℕ × Fin 3) :
    (4 * (x.2.1 + 1) - (x.2.2 + 1)) * 4 ^ x.1 = 32 ↔ x = (2, 0, 1) := by
  obtain ⟨j, n, i⟩ := x
  refine ⟨?_, fun h => by cases h; decide⟩
  intro h
  change (4 * (n + 1) - ((i : ℕ) + 1)) * 4 ^ j = 32 at h
  have hi := i.isLt
  have hpos : 0 < 4 * (n + 1) - ((i : ℕ) + 1) := by omega
  have hb : 4 ^ j ≤ 32 := h ▸ Nat.le_mul_of_pos_left _ hpos
  have hj : j < 3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (4 : ℕ))).mp
    (hb.trans_lt (by decide : 32 < (4 : ℕ) ^ 3))
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · norm_num at h
    omega
  · norm_num at h
    omega
  · norm_num at h
    have hn : n = 0 := by omega
    have hi' : i = 1 := Fin.ext (by change (i : ℕ) = 1; omega)
    simp [hn, hi']

private theorem upper_index_eq (x : ℕ × ℕ) :
    4 * (x.2 + 1) * 4 ^ x.1 = 32 ↔ x = (0, 7) ∨ x = (1, 1) := by
  obtain ⟨j, n⟩ := x
  refine ⟨?_, ?_⟩
  · intro h
    change 4 * (n + 1) * 4 ^ j = 32 at h
    have hdvd : 4 ^ (j + 1) ∣ 32 := ⟨n + 1, by rw [← h, pow_succ]; ac_rfl⟩
    have hb := Nat.le_of_dvd (by decide : 0 < 32) hdvd
    have hj : j + 1 < 3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (4 : ℕ))).mp
      (hb.trans_lt (by decide : 32 < (4 : ℕ) ^ 3))
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · norm_num at h ⊢
      omega
    · norm_num at h ⊢
      omega
  · rintro (h | h) <;> cases h <;> decide

private theorem hasSum_spikeLower (q : ℂ) : HasSum (fun x : ℕ × ℕ × Fin 3 =>
    q ^ x.1 * spike ((4 * (x.2.1 + 1) - (x.2.2 + 1)) * 4 ^ x.1)) (q ^ 2) := by
  refine (hasSum_ite_eq ((2, 0, 1) : ℕ × ℕ × Fin 3) (q ^ 2)).congr_fun fun x => ?_
  simp only [spike, lower_index_eq]
  by_cases h : x = (2, 0, 1)
  · subst x
    simp
  · simp [h]

private theorem hasSum_spikeUpper (q : ℂ) : HasSum (fun x : ℕ × ℕ =>
    q ^ x.1 * (q - 1) * spike (4 * (x.2 + 1) * 4 ^ x.1)) ((q - 1) + q * (q - 1)) := by
  refine ((hasSum_ite_eq ((0, 7) : ℕ × ℕ) (q - 1)).add
    (hasSum_ite_eq ((1, 1) : ℕ × ℕ) (q * (q - 1)))).congr_fun fun x => ?_
  simp only [spike, upper_index_eq]
  by_cases h₀ : x = (0, 7)
  · subst x
    simp
  · by_cases h₁ : x = (1, 1)
    · subst x
      simp
    · simp [h₀, h₁]

private theorem hasSum_spikeRows (q : ℂ) : HasSum (fun x : ℕ × ℕ =>
    q ^ x.1 * ∑ i : Fin 3, spike ((4 * (x.2 + 1) - (i + 1)) * 4 ^ x.1)) (q ^ 2) := by
  refine (hasSum_ite_eq ((2, 0) : ℕ × ℕ) (q ^ 2)).congr_fun ?_
  rintro ⟨j, n⟩
  by_cases h : (j, n) = (2, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [Fin.sum_univ_three]
    norm_num [spike]
  · have hzero (i : Fin 3) : (4 * (n + 1) - ((i : ℕ) + 1)) * 4 ^ j ≠ 32 := fun hi =>
      h (congrArg (fun x : ℕ × ℕ × Fin 3 => (x.1, x.2.1)) ((lower_index_eq (j, n, i)).mp hi))
    simp [spike, hzero, h]

-- In the composite base four, 32 has cofactor two and exponent two. Check the two series
-- on the left separately, and the unweighted series on the right, at the nontrivial weight q = 2.
example :
    (∑' x : ℕ × ℕ, (2 : ℂ) ^ x.1 *
      ∑ i : Fin 3, spike ((4 * (x.2 + 1) - (i + 1)) * 4 ^ x.1)) = 4 ∧
    (∑' x : ℕ × ℕ, (2 : ℂ) ^ x.1 * (2 - 1) * spike (4 * (x.2 + 1) * 4 ^ x.1)) = 3 ∧
    (∑' m : ℕ, spike (m + 1)) = 1 := by
  have h (m : ℕ) : m + 1 = 32 ↔ m = 31 := by omega
  refine ⟨?_, ?_, ?_⟩
  · convert (hasSum_spikeRows 2).tsum_eq using 1
    norm_num
  · convert (hasSum_spikeUpper 2).tsum_eq using 1
    norm_num
  · simpa only [spike, h] using (hasSum_ite_eq 31 (1 : ℂ)).tsum_eq

-- The singular geometric parameter q = 1 leaves the lower contribution unchanged and
-- annihilates the upper contribution, without dividing by q − 1.
example :
    (∑' x : ℕ × ℕ, (1 : ℂ) ^ x.1 *
      ∑ i : Fin 3, spike ((4 * (x.2 + 1) - (i + 1)) * 4 ^ x.1)) = 1 ∧
    (∑' x : ℕ × ℕ, (1 : ℂ) ^ x.1 * (1 - 1) * spike (4 * (x.2 + 1) * 4 ^ x.1)) = 0 := by
  constructor
  · simpa using (hasSum_spikeRows 1).tsum_eq
  · simp

example :
    ∑' x : ℕ × ℕ, ((2 : ℂ) ^ x.1 *
      ∑ i : Fin 3, spike ((4 * (x.2 + 1) - (i + 1)) * 4 ^ x.1)
      - 2 ^ x.1 * (2 - 1) * spike (4 * (x.2 + 1) * 4 ^ x.1)) = ∑' m : ℕ, spike (m + 1) :=
  tsum_baseAdic_parametric_multisection 4 (by decide) 2 spike
    (hasSum_spikeLower 2).summable (hasSum_spikeUpper 2).summable

private def topWeight (j : ℕ) : ℂ := 3 - 5 * (j : ℂ)

private theorem hasSum_spikeWeightedUpper : HasSum (fun x : ℕ × ℕ =>
    topWeight x.1 * spike (4 * (x.2 + 1) * 4 ^ x.1)) 1 := by
  have h : (3 : ℂ) + (-2) = 1 := by norm_num
  rw [← h]
  refine ((hasSum_ite_eq ((0, 7) : ℕ × ℕ) (3 : ℂ)).add
    (hasSum_ite_eq ((1, 1) : ℕ × ℕ) (-2 : ℂ))).congr_fun fun x => ?_
  simp only [spike, upper_index_eq]
  by_cases h₀ : x = (0, 7)
  · subst x
    norm_num [topWeight]
  · by_cases h₁ : x = (1, 1)
    · subst x
      norm_num [topWeight]
    · simp [h₀, h₁]

-- The unique lower term contributes 2² = 4; the two upper terms contribute 3 and −2.
example :
    (∑' x : ℕ × ℕ, (∑ i : Fin 3, (2 : ℂ) ^ x.1 *
      spike ((4 * (x.2 + 1) - (i + 1)) * 4 ^ x.1)
        + topWeight x.1 * spike (4 * (x.2 + 1) * 4 ^ x.1))) = 5 := by
  have h : (2 : ℂ) ^ 2 + 1 = 5 := by norm_num
  simpa only [Finset.mul_sum, h] using ((hasSum_spikeRows 2).add hasSum_spikeWeightedUpper).tsum_eq

-- Independently compute the right-hand series: its only nonzero term is at m + 1 = 32.
example : (∑' m : ℕ, ((2 : ℂ) ^ padicValNat 4 (m + 1) +
    ∑ j ∈ Finset.range (padicValNat 4 (m + 1)), topWeight j) * spike (m + 1)) = 5 := by
  refine ((hasSum_ite_eq 31 (5 : ℂ)).congr_fun fun m => ?_).tsum_eq
  by_cases hm : m = 31
  · subst m
    have hval : padicValNat 4 32 = 2 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    norm_num [spike, hval, topWeight, Finset.sum_range_succ]
  · have hne : m + 1 ≠ 32 := by omega
    simp [spike, hm, hne]

-- A coefficient at index 2 has valuation zero, so the upper-weight sum is empty.
example : (2 : ℂ) ^ padicValNat 4 2 +
    ∑ j ∈ Finset.range (padicValNat 4 2), topWeight j = 1 := by
  have hval : padicValNat 4 2 = 0 :=
    Nat.padicValNat_def.trans (multiplicity_eq_zero_of_not_dvd (by decide))
  simp [hval]

example :
    ∑' x : ℕ × ℕ, (∑ i : Fin 3, (2 : ℂ) ^ x.1 *
      spike ((4 * (x.2 + 1) - (i + 1)) * 4 ^ x.1)
        + topWeight x.1 * spike (4 * (x.2 + 1) * 4 ^ x.1)) =
      ∑' m : ℕ, ((2 : ℂ) ^ padicValNat 4 (m + 1) +
        ∑ j ∈ Finset.range (padicValNat 4 (m + 1)), topWeight j) * spike (m + 1) :=
  tsum_baseAdic_weighted_multisection 4 (by decide) (fun j => 2 ^ j) topWeight spike
    (hasSum_spikeLower 2).summable hasSum_spikeWeightedUpper.summable

end MetaMathlibExt
