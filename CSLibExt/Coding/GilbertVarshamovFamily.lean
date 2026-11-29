/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import MathlibExt.InformationTheory.HammingBallVolume

/-!
# The greedy Gilbert–Varshamov lemma for code families

In a nonempty family of binary linear codes of length `n` and fixed positive dimension `k`,
suppose each nonzero word lies in equally many family members. If there are fewer than
`(2 ^ n - 1) / (2 ^ k - 1)` nonzero words of weight below `d`, a member has minimum distance
at least `d`. In particular, for `0 < δ < 1/2` and fixed `0 < r < 1 - H₂(δ)`, at every
sufficiently large length `n` every such nonempty family of dimension `⌊r n⌋` contains a
member of minimum distance at least `⌈δ n⌉`. Here `H₂` is binary entropy in bits.

## References

* A. R. Calderbank and Peter W. Shor, *Good quantum error-correcting codes exist*,
  Phys. Rev. A 54 (1996), 1098–1105, Section V, Lemma 3 and equations (23)–(26).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland, Amsterdam, 1977, Chapter 17, proof of Theorem 31, pp. 557–558,
  credited by Calderbank and Shor for the counting argument.
* V. Guruswami, A. Rudra, and M. Sudan, *Essential Coding Theory*, draft of August 26, 2025,
  Proposition 3.3.3 (i), for the entropy estimate on Hamming ball volume.
-/

namespace Cslib.CodingTheory.GilbertVarshamov

open Finset LinearCode Module

open Classical in
private theorem exists_le_minDist_of_uniform_family_of_lt {n k d W : ℕ}
    (F : Finset (LinearCode (ZMod 2) (Fin n))) (hF : F.Nonempty) (hk : 1 ≤ k)
    (hDim : ∀ C ∈ F, finrank (ZMod 2) C = k)
    (hUniform : ∀ v, v ≠ 0 → (F.filter fun C ↦ v ∈ C).card = W)
    (hSmall : (∑ j ∈ Ico 1 d, n.choose j) * (2 ^ k - 1) < 2 ^ n - 1) :
    ∃ C ∈ F, (d : ℕ∞) ≤ C.minDist := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨C, hC⟩ := hF
    exact ⟨C, hC, by simp⟩
  let words := (univ : Finset (Fin n → ZMod 2)).erase 0
  let bad := (Hamming.ball (0 : Fin n → ZMod 2) (d - 1)).erase 0
  let incidence : LinearCode (ZMod 2) (Fin n) → (Fin n → ZMod 2) → Prop :=
    fun C v ↦ v ∈ C
  have hWords : words.card = 2 ^ n - 1 := by
    simp [words, card_erase_of_mem, ZMod.card]
  have hBad : bad.card = ∑ j ∈ Ico 1 d, n.choose j := by
    have hzero : (0 : Fin n → ZMod 2) ∈ Hamming.ball (0 : Fin n → ZMod 2) (d - 1) := by
      simp only [Hamming.mem_ball, hammingDist_self, Nat.zero_le]
    dsimp only [bad]
    rw [card_erase_of_mem hzero, Hamming.card_ball, Fintype.card_fin, ZMod.card,
      Nat.sub_add_cancel hd]
    simp only [Nat.reduceSub, one_pow, mul_one]
    rw [sum_range_eq_add_Ico _ hd, Nat.choose_zero_right, Nat.add_sub_cancel_left]
  have hAbove (C : LinearCode (ZMod 2) (Fin n)) (hC : C ∈ F) :
      (words.bipartiteAbove incidence C).card = 2 ^ k - 1 := by
    have he : words.bipartiteAbove incidence C = (univ.filter (· ∈ C)).erase 0 := by
      ext v
      simp [words, incidence, and_comm]
    rw [he, card_erase_of_mem (by simp), card_filter_mem, hDim C hC, ZMod.card]
  have hBelow {v : Fin n → ZMod 2} (hv : v ≠ 0) :
      (F.bipartiteBelow incidence v).card = W := hUniform v hv
  -- Count the nonzero codeword incidences in both orders.
  have hCount : F.card * (2 ^ k - 1) = (2 ^ n - 1) * W := calc
    _ = ∑ C ∈ F, (words.bipartiteAbove incidence C).card := by
      rw [sum_congr rfl hAbove, sum_const, smul_eq_mul]
    _ = ∑ v ∈ words, (F.bipartiteBelow incidence v).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow incidence
    _ = _ := by
      rw [sum_congr rfl (fun v hv ↦ hBelow (ne_of_mem_erase hv)), sum_const,
        smul_eq_mul, hWords]
  have hK : 0 < 2 ^ k - 1 := by
    have : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide) (by omega)
    omega
  have hW : 0 < W := by
    by_contra! h
    rw [show W = 0 by omega, mul_zero] at hCount
    exact (Nat.mul_pos hF.card_pos hK).ne' hCount
  by_contra! h
  have hCover : F.card ≤ bad.card * W := by
    simpa only [smul_eq_mul, mul_one] using
      (card_nsmul_le_card_nsmul (R := ℕ) (s := F) (t := bad) incidence (m := 1) (n := W)
        (fun C hC ↦ by
          have hlow := h C hC
          rw [minDist_eq_minWeight, ← not_le, le_minWeight_iff] at hlow
          push Not at hlow
          obtain ⟨v, hvC, hv0, hv⟩ := hlow
          have hvlt : hammingNorm v < d := by exact_mod_cast hv
          refine card_pos.mpr ⟨v, ?_⟩
          rw [mem_bipartiteAbove, mem_erase]
          refine ⟨⟨hv0, ?_⟩, hvC⟩
          rw [Hamming.mem_ball, hammingDist_zero_left]
          omega)
        (fun v hv ↦ (hUniform v (ne_of_mem_erase hv)).le))
  have hLe : (2 ^ n - 1) * W ≤ (bad.card * (2 ^ k - 1)) * W := by
    rw [← hCount, mul_right_comm bad.card]
    exact Nat.mul_le_mul_right _ hCover
  rw [← hBad] at hSmall
  exact (Nat.mul_lt_mul_of_pos_right hSmall hW).not_ge hLe

open Classical in
/-- **The greedy Gilbert–Varshamov lemma for code families.** Consider a nonempty finite
set `F` of length-`n` binary linear codes, with each nonzero word belonging to exactly `W`
members of `F`. If all members have dimension `k ≥ 1` and the number
`∑ j ∈ Ico 1 d, n.choose j` of nonzero words of weight less than `d`, multiplied by `2^k - 1`,
is strictly less than `2^n - 1`, some member has minimum distance at least the natural number
`d`. This is the cross-multiplied form of the ratio criterion, since `2^k - 1` is positive.
The sum is empty for `d ≤ 1`. The distance is measured in `ℕ∞` as in `LinearCode.minDist`,
with infinity for a code having fewer than two words (excluded here by `k ≥ 1`).

For real `0 < δ < 1/2` and `0 < r < 1 - H₂(δ)`, there is a length threshold beyond which,
for each `n` and `W`, every such nonempty uniform family of dimension `⌊r n⌋₊` has a member
of minimum distance at least `⌈δ n⌉₊`. Here `H₂(δ) = Real.binEntropy δ / Real.log 2`.

Source: A. R. Calderbank and Peter W. Shor, *Good quantum error-correcting codes exist*,
Phys. Rev. A 54 (1996), Section V, Lemma 3 and equations (23)–(26). The finite criterion omits
zero from the bad-word count, unlike the sufficient bound in equation (26). -/
public theorem exists_le_minDist_of_uniform_family :
    (∀ {n k d W : ℕ} (F : Finset (LinearCode (ZMod 2) (Fin n))),
      F.Nonempty → 1 ≤ k → (∀ C ∈ F, finrank (ZMod 2) C = k) →
      (∀ v, v ≠ 0 → (F.filter fun C ↦ v ∈ C).card = W) →
      (∑ j ∈ Ico 1 d, n.choose j) * (2 ^ k - 1) < 2 ^ n - 1 →
      ∃ C ∈ F, (d : ℕ∞) ≤ C.minDist) ∧
    (∀ {δ r : ℝ}, 0 < δ → δ < 1 / 2 → 0 < r → r < 1 - Real.binEntropy δ / Real.log 2 →
      ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Finset (LinearCode (ZMod 2) (Fin n))) {W : ℕ},
        F.Nonempty → (∀ C ∈ F, finrank (ZMod 2) C = ⌊r * n⌋₊) →
        (∀ v, v ≠ 0 → (F.filter fun C ↦ v ∈ C).card = W) →
        ∃ C ∈ F, (⌈δ * n⌉₊ : ℕ∞) ≤ C.minDist) := by
  refine ⟨exists_le_minDist_of_uniform_family_of_lt, ?_⟩
  intro δ r hδ₀ hδ₁ hr₀ hr
  refine ⟨max 1 ⌈1 / r⌉₊, ?_⟩
  intro n hn F W hF hDim hUniform
  have hn₀ : 0 < n := (le_max_left _ _).trans hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  let k := ⌊r * (n : ℝ)⌋₊
  let d := ⌈δ * (n : ℝ)⌉₊
  have hkn : 1 / r ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hk : 1 ≤ k := (Nat.one_le_floor_iff _).mpr (by
    simpa only [mul_comm] using (div_le_iff₀ hr₀).mp hkn)
  have hd : 0 < d := Nat.ceil_pos.mpr (mul_pos hδ₀ hnR)
  have hRadius : ((d - 1 : ℕ) : ℝ) ≤ δ * n := by
    apply le_of_lt
    rw [← Nat.lt_ceil]
    exact Nat.sub_lt hd Nat.one_pos
  let volume := ∑ j ∈ range d, n.choose j
  have hVolume : (volume : ℝ) ≤ Real.exp (n * Real.binEntropy δ) := by
    have h := MathlibExt.InformationTheory.HammingBallVolume.sum_choose_mul_pow_le_exp
      (q := 2) (n := n) (e := d - 1) (by decide) hδ₀.le (by linarith) hRadius
    simpa only [volume, Nat.sub_add_cancel hd, Nat.reduceSub, one_pow, mul_one,
      Real.qaryEntropy_two] using h
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hEntropy : Real.binEntropy δ < (1 - r) * Real.log 2 :=
    (div_lt_iff₀ hlog).mp (by linarith)
  have hPow (m : ℕ) : (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hkPow : (2 : ℝ) ^ k ≤ Real.exp (n * r * Real.log 2) := by
    rw [hPow, Real.exp_le_exp, mul_comm (n : ℝ) r]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hr₀.le hnR.le)) hlog.le
  have hFull : volume * 2 ^ k < 2 ^ n := by
    exact_mod_cast calc
      (volume : ℝ) * 2 ^ k ≤ Real.exp (n * Real.binEntropy δ) * Real.exp (n * r * Real.log 2) :=
        mul_le_mul hVolume hkPow (by positivity) (Real.exp_pos _).le
      _ = Real.exp (n * Real.binEntropy δ + n * r * Real.log 2) := (Real.exp_add _ _).symm
      _ < (2 : ℝ) ^ n := by
        rw [hPow, Real.exp_lt_exp]
        nlinarith [mul_lt_mul_of_pos_left hEntropy hnR]
  have hSplit : volume = 1 + ∑ j ∈ Ico 1 d, n.choose j := by
    dsimp only [volume]
    rw [sum_range_eq_add_Ico _ hd, Nat.choose_zero_right]
  refine exists_le_minDist_of_uniform_family_of_lt F hF hk hDim hUniform ?_
  calc
    (∑ j ∈ Ico 1 d, n.choose j) * (2 ^ k - 1) ≤ (∑ j ∈ Ico 1 d, n.choose j) * 2 ^ k :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ < volume * 2 ^ k := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ ≤ 2 ^ n - 1 := by omega

end Cslib.CodingTheory.GilbertVarshamov
