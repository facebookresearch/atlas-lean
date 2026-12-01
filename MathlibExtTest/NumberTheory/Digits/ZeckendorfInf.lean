/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import MathlibExt.NumberTheory.Digits.ZeckendorfMaxBlockScaling

/-! # Tests for the value of a Zeckendorf expansion and its lower representative -/

open MetaMathlibExt

private def finiteDigits (k : ℕ) : ℕ := if k = 0 ∨ k = 2 then 1 else 0
private def evenDigits (k : ℕ) : ℕ := if k % 2 = 0 then 1 else 0
private noncomputable def weight (k : ℕ) : ℝ := (1 / 2) ^ (k + 1)

-- The finite example has last digit at 2. The infinite example has a nonzero digit past
-- every candidate last index. This is the only test lemma that opens the definition.
private theorem inf_examples :
    (lStarInf [1, 1] finiteDigits = fun k => if k = 0 ∨ 3 ≤ k then 1 else 0) ∧
      lStarInf [1, 1] evenDigits = evenDigits := by
  classical
  unfold lStarInf
  constructor
  · have hafter (i : ℕ) (hi : 2 < i) : finiteDigits i = 0 := by
      simp [finiteDigits, show i ≠ 0 by omega, hi.ne']
    have hlast : ∃ c, finiteDigits c ≠ 0 ∧ ∀ i, c < i → finiteDigits i = 0 :=
      ⟨2, by decide, hafter⟩
    have hc : hlast.choose = 2 := by
      rcases lt_trichotomy hlast.choose 2 with hlt | heq | hgt
      · have hz : finiteDigits 2 = 0 := hlast.choose_spec.2 2 hlt
        simp [finiteDigits] at hz
      · exact heq
      · exact (hlast.choose_spec.1 (hafter _ hgt)).elim
    rw [dite_eq_left hlast, hc]
    funext k
    rcases lt_trichotomy k 2 with hk | rfl | hk
    · simp [finiteDigits, hk, hk.ne, show ¬ 3 ≤ k by omega]
    · decide
    · rw [ite_eq_right (by omega), ite_eq_right hk.ne', ite_eq_left (Or.inr (by omega)),
        maxLStarBlock_of_le (show 2 + 1 ≤ k by omega)]
      rcases Nat.mod_two_eq_zero_or_one (k - 3) with h | h <;> simp [h]
  · have h : ¬ ∃ c, evenDigits c ≠ 0 ∧ ∀ i, c < i → evenDigits i = 0 := by
      rintro ⟨c, -, hc⟩
      simpa [evenDigits] using hc (2 * (c + 1)) (by omega)
    rw [dite_eq_right h]

-- The original digits contribute 1/2 + 1/8.
example : (∑' k, (finiteDigits k : ℝ) * weight k) = 5 / 8 := by
  rw [tsum_eq_sum (s := Finset.range 3) (fun k hk => by
    simp only [Finset.mem_range] at hk
    simp [finiteDigits, show k ≠ 0 by omega, show k ≠ 2 by omega])]
  norm_num [Finset.sum_range_succ, finiteDigits, weight]

-- The lower representative contributes 1/2 plus a geometric tail beginning at 1/16.
example : (∑' k, (lStarInf [1, 1] finiteDigits k : ℝ) * weight k) = 5 / 8 := by
  rw [inf_examples.1]
  have htail (k : ℕ) : ((if k + 3 = 0 ∨ 3 ≤ k + 3 then 1 else 0 : ℕ) : ℝ) *
      weight (k + 3) = (1 / 16 : ℝ) * (1 / 2) ^ k := by
    simp [weight, show 3 ≤ k + 3 by omega, show k + 3 + 1 = 4 + k by omega, pow_add]
    norm_num
  have hs : Summable (fun k => ((if k = 0 ∨ 3 ≤ k then 1 else 0 : ℕ) : ℝ) * weight k) :=
    (summable_nat_add_iff 3).mp (by simpa only [htail] using summable_geometric_two.mul_left (1 / 16))
  rw [← hs.sum_add_tsum_nat_add 3, tsum_congr htail, tsum_mul_left, tsum_geometric_two]
  norm_num [Finset.sum_range_succ, weight]

-- Nonzero digits on the even indices contribute a geometric series of ratio 1/4.
private theorem even_value : (∑' k, (evenDigits k : ℝ) * weight k) = 2 / 3 := by
  have hsupp : Function.support (fun k => (evenDigits k : ℝ) * weight k) ⊆
      Set.range (fun n : ℕ => 2 * n) := by
    intro k hk
    have he : k % 2 = 0 := by
      by_contra h
      exact hk (by simp [evenDigits, h])
    exact ⟨k / 2, show 2 * (k / 2) = k by omega⟩
  have hinj : Function.Injective (fun n : ℕ => 2 * n) := by
    intro a b h
    change 2 * a = 2 * b at h
    omega
  rw [← hinj.tsum_eq hsupp]
  have hterm (n : ℕ) : (evenDigits (2 * n) : ℝ) * weight (2 * n) =
      (1 / 2 : ℝ) * (1 / 4) ^ n := by
    simp [evenDigits, weight, pow_succ, pow_mul]
    norm_num [mul_comm]
    rw [one_div, inv_pow]
  rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

example : (∑' k, (lStarInf [1, 1] evenDigits k : ℝ) * weight k) = 2 / 3 := by
  rw [inf_examples.2, even_value]

example {Q : ℕ → ℝ} (hQ : StrictAnti Q) (hQ01 : ∀ n, 0 < Q n ∧ Q n < 1)
    (hbij : Set.BijOn (fun ε : ℕ → ℕ => ∑' k, (ε k : ℝ) * Q k) (lStarCollection [1, 1])
      (Set.Ioo 0 1)) (hε : finiteDigits ∈ lStarCollection [1, 1]) :
    (∑' k, (finiteDigits k : ℝ) * Q k) = ∑' k, (lStarInf [1, 1] finiteDigits k : ℝ) * Q k :=
  tsum_lStarInf_mul_eq [1, 1] (by decide) (by decide) hQ hQ01 hbij hε
