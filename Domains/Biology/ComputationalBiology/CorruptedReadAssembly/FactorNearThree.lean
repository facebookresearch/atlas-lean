/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.CorruptedReadAssembly.SharpDecoder
public import Domains.Biology.ComputationalBiology.CorruptedReadAssembly.ConstantFactor

/-!
# Approximate reconstruction with factor near 3 (development module)

For `C > 3`, the adaptive-cut decoder with window `m = 134941 e + 97046` and threshold
`τ = 28 e + 22`, where `e = ⌊ε L⌋₊`, is an approximate reconstruction algorithm with
approximation factor `C` once `ε` is small enough.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.CorruptedReadAssembly

open Finset Cslib.Algorithms.Lean

variable {α : Type*}

-- The decoder used for a factor near 3.
noncomputable def sharpDecoder [DecidableEq α] (ε : ℝ) (L n : ℕ) :
    Multiset (List α) → List α :=
  cutDecoder (n + 1) (134941 * ⌊ε * L⌋₊ + 97046) (28 * ⌊ε * L⌋₊ + 22)

-- The error arithmetic of the factor-near-3 decoder.
theorem ed_le_near_three {L n e d : ℕ} {ε C : ℝ} (hε : 0 < ε) (hC : 3 < C)
    (heL : (e : ℝ) ≤ ε * L) (hεη : 135453 * ε ≤ (C - 3) / (2 * (C + 3)))
    (hLη : 97414 ≤ (C - 3) / (2 * (C + 3)) * L)
    (hLn : 3 * (L : ℝ) ≤ (C - 3) / 2 * ε * n) (hm : 135453 * e + 97414 ≤ L)
    (hmul : (L - (134941 * e + 97046) - (512 * e + 368)) * d ≤
      (L - (134941 * e + 97046) - (512 * e + 368)) * (2 * (L + (2 * (6 * e + 6) - 1)) + 3 * e) +
        3 * e * n) :
    (d : ℝ) ≤ C * ε * n := by
  obtain ⟨D, hDdef⟩ : ∃ D, D = L - (134941 * e + 97046) - (512 * e + 368) := ⟨_, rfl⟩
  rw [← hDdef] at hmul
  have h2b : 2 * (6 * e + 6) - 1 = 12 * e + 11 := by omega
  rw [h2b] at hmul
  have hDL : D + 135453 * e + 97414 = L := by omega
  have hDLR : (D : ℝ) + 135453 * e + 97414 = L := by exact_mod_cast hDL
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hC3 : (0 : ℝ) < C + 3 := by linarith
  set η := (C - 3) / (2 * (C + 3)) with hηdef
  have hη2 : 1 - 2 * η = 6 / (C + 3) := by
    rw [hηdef]; field_simp; ring
  have hL0 : (0 : ℝ) < L := by
    rcases (Nat.cast_nonneg L : (0 : ℝ) ≤ L).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hLη
      norm_num at hLη
  have hDR : 6 / (C + 3) * L ≤ D := by
    have : (135453 : ℝ) * e ≤ η * L := by
      calc (135453 : ℝ) * e ≤ 135453 * (ε * L) := by linarith
        _ = (135453 * ε) * L := by ring
        _ ≤ η * L := mul_le_mul_of_nonneg_right hεη hL0.le
    rw [← hη2]
    linarith
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hDR
  have hmulR : (D : ℝ) * d ≤ (D : ℝ) * (2 * ((L : ℝ) + (12 * e + 11)) + 3 * e) + 3 * e * n := by
    have := (Nat.cast_le (α := ℝ)).2 hmul
    push_cast at this
    linarith
  have hA : 2 * ((L : ℝ) + (12 * e + 11)) + 3 * e ≤ 3 * L := by linarith
  have hB : (3 : ℝ) * e * n ≤ 3 * (ε * L) * n := by
    have := mul_le_mul_of_nonneg_right heL hn0
    linarith
  have key : (D : ℝ) * d ≤ (D : ℝ) * (C * ε * n) := by
    have hεn : 0 ≤ ε * n := by positivity
    have h1 : (D : ℝ) * (2 * ((L : ℝ) + (12 * e + 11)) + 3 * e) ≤ D * (3 * L) :=
      mul_le_mul_of_nonneg_left hA hD0.le
    have h2 : 3 * (ε * L) * n ≤ (D : ℝ) * ((C + 3) / 2 * ε * n) := by
      have := mul_le_mul_of_nonneg_right hDR (show (0 : ℝ) ≤ (C + 3) / 2 * ε * n by positivity)
      have e1 : 6 / (C + 3) * L * ((C + 3) / 2 * ε * n) = 3 * (ε * L) * n := by
        field_simp
        ring
      linarith
    have h3 : (D : ℝ) * (3 * L) ≤ (D : ℝ) * ((C - 3) / 2 * ε * n) :=
      mul_le_mul_of_nonneg_left hLn hD0.le
    calc (D : ℝ) * d ≤ D * (3 * L) + 3 * (ε * L) * n := by linarith
      _ ≤ D * ((C - 3) / 2 * ε * n) + D * ((C + 3) / 2 * ε * n) := by linarith
      _ = (D : ℝ) * (C * ε * n) := by ring
  exact le_of_mul_le_mul_left key hD0

-- The sharp-window failure term: `(n + 1)^4 / 2^{91 D + 1} ≤ δ / 4`.
theorem fail_term3_le {n e E₀ D : ℕ} {δ : ℝ} (hδ : 0 < δ) (hn1 : 1 ≤ n)
    (hlog : Real.log n ≤ (e + 2 : ℕ)) (heE : E₀ ≤ e) (hE₀ : 4 / δ < 2 ^ E₀)
    (hD : 1054 * e + 758 ≤ D) :
    ((n : ℝ) + 1) ^ 4 / 2 ^ (91 * D + 1) ≤ δ / 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn4 := natCast_le_four_pow hn1 hlog
  have h1 : ((n : ℝ) + 1) ^ 4 ≤ 2 ^ (8 * e + 20) := by
    have h2n : (n : ℝ) + 1 ≤ 2 * 4 ^ (e + 2) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have h4 : (4 : ℝ) ^ (e + 2) = 2 ^ (2 * (e + 2)) := by rw [pow_mul]; norm_num
    calc ((n : ℝ) + 1) ^ 4 ≤ (2 * 4 ^ (e + 2)) ^ 4 := pow_le_pow_left₀ (by positivity) h2n 4
      _ = 2 ^ (8 * e + 20) := by
          rw [h4, ← pow_succ', ← pow_mul]; congr 1; ring
  have hp : (0 : ℝ) < 2 ^ (91 * D + 1) := by positivity
  rw [div_le_iff₀ hp]
  have hsplit : (2 : ℝ) ^ (91 * D + 1) =
      2 ^ (8 * e + 20) * (2 ^ e * 2 ^ (91 * D + 1 - (8 * e + 20) - e)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h2e : (2 : ℝ) ^ E₀ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) heE
  have hδ4 : 4 ≤ δ * 2 ^ E₀ := by
    rw [div_lt_iff₀ hδ] at hE₀
    linarith
  have hone : (1 : ℝ) ≤ δ / 4 * (2 ^ e * 2 ^ (91 * D + 1 - (8 * e + 20) - e)) := by
    have h0 : (1 : ℝ) ≤ 2 ^ (91 * D + 1 - (8 * e + 20) - e) := one_le_pow₀ (by norm_num)
    have h4e : (4 : ℝ) ≤ δ * 2 ^ e := by
      have := mul_le_mul_of_nonneg_left h2e hδ.le
      linarith
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) e]
  have h8 : (0 : ℝ) ≤ 2 ^ (8 * e + 20) := by positivity
  rw [hsplit]
  nlinarith

set_option maxRecDepth 100000 in
-- **Success of the factor-near-3 decoder at one sequence length.**
open scoped Classical in
theorem one_sub_le_prob_succeeds_sharp [Fintype α] [DecidableEq α] [Nonempty α]
    (hk : 2 ≤ Fintype.card α) {n L N : ℕ} {ε δ C : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2 ^ 20)
    (hC : 3 < C) (hεη : 135453 * ε ≤ (C - 3) / (2 * (C + 3))) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hL1 : 1 ≤ L) (h7 : 7 * L ≤ n) (hLbig : (2 : ℝ) ^ 19 ≤ L)
    (hLη : 97414 ≤ (C - 3) / (2 * (C + 3)) * L) (hLn : 3 * (L : ℝ) ≤ (C - 3) / 2 * ε * n)
    (hcovN : ⌊1 / ε⌋₊ * coverageNumber n L δ ≤ N)
    (hf1 : (n : ℝ) ^ 2 / 2 ^ ((512 * ⌊ε * L⌋₊ + 368) / 16) ≤ δ / 4)
    (hf2 : 4 * (L : ℝ) ^ 2 * δ ^ 2 /
      ((1 - δ) ^ 2 * ((6 * ⌊ε * L⌋₊ + 6 : ℕ) : ℝ) * ((n - L + 1 : ℕ) : ℝ)) ≤ δ / 2)
    (hf3 : ((n : ℝ) + 1) ^ 4 / 2 ^ (91 * (1054 * ⌊ε * L⌋₊ + 758) + 1) ≤ δ / 4) :
    1 - δ ≤ prob {ω : Outcome α n L N | Succeeds ε C (sharpDecoder ε L n) ω} := by
  obtain ⟨e, he⟩ : ∃ e, e = ⌊ε * L⌋₊ := ⟨_, rfl⟩
  rw [← he] at hf1 hf2 hf3
  have hεL0 : 0 ≤ ε * L := by positivity
  have heL : (e : ℝ) ≤ ε * L := by rw [he]; exact Nat.floor_le hεL0
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hLn' : L ≤ n := by omega
  have heL20 : (e : ℝ) ≤ L / 2 ^ 20 := by
    calc (e : ℝ) ≤ ε * L := heL
      _ ≤ 1 / 2 ^ 20 * L := mul_le_mul_of_nonneg_right hε1 (by positivity)
      _ = L / 2 ^ 20 := by ring
  -- sizes
  have hL19 : (524288 : ℝ) ≤ L := by
    have := hLbig
    norm_num at this
    exact_mod_cast this
  have hL2 : 2 * (134941 * e + 97046) + (512 * e + 368) + e + 1 ≤ L := by
    have : (2 * (134941 * (e : ℝ) + 97046) + (512 * e + 368) + e + 1) ≤ L := by
      have h20 : (e : ℝ) ≤ L / 1048576 := by
        have := heL20
        norm_num at this
        exact this
      linarith
    exact_mod_cast this
  have hm : 135453 * e + 97414 ≤ L := by linarith
  have hbL : 6 * e + 6 ≤ L := by linarith
  have hmb : 3 * L ≤ ⌊1 / ε⌋₊ * (6 * e + 6) := by
    have h1ε : (1 : ℝ) / ε - 1 < ⌊1 / ε⌋₊ := Nat.sub_one_lt_floor _
    have hinv : (2 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε]
      have : (2 : ℝ) * (1 / 2 ^ 20) ≤ 1 := by norm_num
      nlinarith
    have hfl : 1 / (2 * ε) ≤ (⌊1 / ε⌋₊ : ℝ) := by
      have : 1 / (2 * ε) = (1 / ε) / 2 := by field_simp
      rw [this]; linarith
    have he1 : ε * L < e + 1 := by rw [he]; exact Nat.lt_floor_add_one _
    have hb6 : 6 * ε * L < 6 * (e : ℝ) + 6 := by linarith
    have : (3 * L : ℝ) ≤ (⌊1 / ε⌋₊ : ℝ) * (6 * e + 6) := by
      calc (3 * L : ℝ) = 1 / (2 * ε) * (6 * ε * L) := by field_simp; ring
        _ ≤ (⌊1 / ε⌋₊ : ℝ) * (6 * e + 6) := by
          apply mul_le_mul hfl hb6.le (by positivity) (by positivity)
    exact_mod_cast this
  have hexp : 134912 * e + 97024 + 1 - (1054 * e + 758) =
      (91 * (1054 * e + 758) + 1) + 9 * (2 * (1054 * e + 758)) * 2 :=
    Nat.sub_eq_of_eq_add (by ring)
  have hJℓ : 2 * (1054 * e + 758) ≤ 134912 * e + 97024 := by linarith
  have h16 : 16 ≤ 512 * e + 368 := by linarith
  have hbin128 : 2 * (134912 * e + 97024) ≤ 128 * (2 * (1054 * e + 758)) := by linarith
  -- the good event implies success
  set S := {ω : Outcome α n L N | Succeeds ε C (sharpDecoder ε L n) ω} with hS
  have hgood : ∀ ω : Outcome α n L N,
      (Separated (512 * e + 368) ((512 * e + 368) / 16) (List.ofFn ω.1) ∧
        SharpWindows (134912 * e + 97024) (1054 * e + 758) (List.ofFn ω.1)) →
      (¬ ∃ j < (n - L + 1) / (6 * e + 6), ∀ i, ω.2 i ∉ blockStarts (n - L + 1) (6 * e + 6) j) →
      ω ∈ S := by
    intro ω hP hQ R hR
    have hg : 2 * (6 * e + 6) - 1 = 12 * e + 11 := Nat.sub_eq_of_eq_add (by ring)
    have hdense : DenseStarts (2 * (6 * e + 6) - 1) ω.2 := by
      by_contra hnd
      exact hQ (exists_forall_notMem_blockStarts_of_not_denseStarts (by linarith) hnd)
    have hX : (sequenceOf ω).length = n := List.length_ofFn
    have hcor : ∀ i, (editDistance ((sequenceOf ω).extract (ω.2 i) (ω.2 i + L))
        (R i)).ret.distance ≤ e := by
      intro i
      rw [he]
      exact Nat.le_floor (hR i)
    have hmL : 134941 * e + 97046 ≤ L := by linarith
    have hdiv : (512 * e + 368) / 16 = 32 * e + 23 := by
      rw [show 512 * e + 368 = 16 * (32 * e + 23) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    have hspec := cutDecoder_spec (X := sequenceOf ω) (T := ω.2) (r := R)
      (m' := 512 * e + 368) (τ := 28 * e + 22)
      (s := (512 * e + 368) / 16) (ℓ := 134912 * e + 97024) (D := 1054 * e + 758)
      hLn' hmL hcor hX hL2 (by linarith) hP.1 (by rw [hdiv]; linarith) hP.2 (by linarith)
      (by linarith) (by linarith) (by rw [hg]; linarith) hdense (by rw [hg]; linarith)
      (by rw [hg]; exact Nat.le_succ_of_le (Nat.le_sub_of_add_le (by linarith)))
    have hdec : sharpDecoder ε L n (received R) =
        cutDecoder (n + 1) (134941 * e + 97046) (28 * e + 22) (univ.val.map R) := by
      simp only [sharpDecoder, he, received]
    show ((editDistance (sequenceOf ω) (sharpDecoder ε L n (received R))).ret.distance : ℝ) ≤
      C * ε * n
    rw [hdec]
    exact ed_le_near_three hε hC heL hεη hLη hLn hm hspec
  have hP := one_sub_add_le_prob S
    (fun x : Fin n → α => Separated (512 * e + 368) ((512 * e + 368) / 16) (List.ofFn x) ∧
      SharpWindows (134912 * e + 97024) (1054 * e + 758) (List.ofFn x))
    (fun T => ¬ ∃ j < (n - L + 1) / (6 * e + 6), ∀ i, T i ∉ blockStarts (n - L + 1) (6 * e + 6) j)
    hgood
  -- the failure fractions
  have hk0 : (0 : ℝ) < (Fintype.card α : ℝ) ^ n := by
    have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    positivity
  have hsepc := card_filter_not_separated_mul_le (α := α) (n := n) hk
    (m := 512 * e + 368) h16
  have hsharpc := card_filter_not_sharpWindows_mul_le (α := α) (n := n) hk
    (ℓ := 134912 * e + 97024) (D := 1054 * e + 758) (J := 2 * (1054 * e + 758)) (le_refl _)
    hJℓ
  have hbin : (2 * (134912 * e + 97024)).choose (2 * (1054 * e + 758)) ≤
      2 ^ (9 * (2 * (1054 * e + 758))) := by
    calc (2 * (134912 * e + 97024)).choose (2 * (1054 * e + 758))
        ≤ (3 * 128) ^ (2 * (1054 * e + 758)) := choose_le_three_mul_pow hbin128
      _ ≤ (2 ^ 9) ^ (2 * (1054 * e + 758)) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (9 * (2 * (1054 * e + 758))) := by rw [← pow_mul]
  have hsplitc : (univ.filter fun x : Fin n → α =>
      ¬ (Separated (512 * e + 368) ((512 * e + 368) / 16) (List.ofFn x) ∧
        SharpWindows (134912 * e + 97024) (1054 * e + 758) (List.ofFn x))).card ≤
      (univ.filter fun x : Fin n → α =>
        ¬ Separated (512 * e + 368) ((512 * e + 368) / 16) (List.ofFn x)).card +
      (univ.filter fun x : Fin n → α =>
        ¬ SharpWindows (134912 * e + 97024) (1054 * e + 758) (List.ofFn x)).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_union, not_and_or] at hx ⊢
    exact hx
  have hf1' : ((univ.filter fun x : Fin n → α =>
        ¬ Separated (512 * e + 368) ((512 * e + 368) / 16) (List.ofFn x)).card : ℝ) /
        (Fintype.card α : ℝ) ^ n ≤ δ / 4 := by
    refine le_trans ?_ hf1
    rw [div_le_div_iff₀ hk0 (by positivity)]
    have := (Nat.cast_le (α := ℝ)).2 hsepc
    push_cast at this
    linarith
  have hnat : (univ.filter fun x : Fin n → α =>
        ¬ SharpWindows (134912 * e + 97024) (1054 * e + 758) (List.ofFn x)).card *
        2 ^ (91 * (1054 * e + 758) + 1) ≤ (n + 1) ^ 4 * Fintype.card α ^ n := by
    rw [hexp, pow_add] at hsharpc
    have hsq : ((2 * (134912 * e + 97024)).choose (2 * (1054 * e + 758))) ^ 2 ≤
        2 ^ (9 * (2 * (1054 * e + 758)) * 2) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hbin 2
    have h1 : (univ.filter fun x : Fin n → α =>
        ¬ SharpWindows (134912 * e + 97024) (1054 * e + 758) (List.ofFn x)).card *
        2 ^ (91 * (1054 * e + 758) + 1) * 2 ^ (9 * (2 * (1054 * e + 758)) * 2) ≤
        (n + 1) ^ 4 * Fintype.card α ^ n * 2 ^ (9 * (2 * (1054 * e + 758)) * 2) := by
      calc _ = (univ.filter fun x : Fin n → α =>
            ¬ SharpWindows (134912 * e + 97024) (1054 * e + 758) (List.ofFn x)).card *
            (2 ^ (91 * (1054 * e + 758) + 1) * 2 ^ (9 * (2 * (1054 * e + 758)) * 2)) :=
              mul_assoc _ _ _
        _ ≤ (n + 1) ^ 4 * (((2 * (134912 * e + 97024)).choose (2 * (1054 * e + 758))) ^ 2 *
            Fintype.card α ^ n) := hsharpc
        _ ≤ (n + 1) ^ 4 * (2 ^ (9 * (2 * (1054 * e + 758)) * 2) * Fintype.card α ^ n) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsq)
        _ = (n + 1) ^ 4 * Fintype.card α ^ n * 2 ^ (9 * (2 * (1054 * e + 758)) * 2) := by
            rw [mul_comm (2 ^ _) (Fintype.card α ^ n), ← mul_assoc]
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  have hf3' : ((univ.filter fun x : Fin n → α =>
        ¬ SharpWindows (134912 * e + 97024) (1054 * e + 758) (List.ofFn x)).card : ℝ) /
        (Fintype.card α : ℝ) ^ n ≤ δ / 4 := by
    refine le_trans ?_ hf3
    rw [div_le_div_iff₀ hk0 (by positivity)]
    have := (Nat.cast_le (α := ℝ)).2 hnat
    push_cast at this
    linarith
  have hcov := le_coverProb_coverageNumber hL1 hLn' hδ
  have hblk := card_exists_empty_block_div_le (N' := N) (b := 6 * e + 6) (m := ⌊1 / ε⌋₊)
    hL1 hLn' (by omega) (by linarith)
    (Nat.le_succ_of_le (Nat.le_sub_of_add_le (by linarith))) hmb hcovN hδ1 hcov
  have hf2' : ((univ.filter fun T : Fin N → Fin (n - L + 1) =>
        ¬ ¬ ∃ j < (n - L + 1) / (6 * e + 6),
          ∀ i, T i ∉ blockStarts (n - L + 1) (6 * e + 6) j).card : ℝ) /
        ((n - L + 1 : ℕ) : ℝ) ^ N ≤ δ / 2 := by
    simp only [not_not]
    exact le_trans (by convert hblk using 3) hf2
  have hsum : ((univ.filter fun x : Fin n → α =>
      ¬ (Separated (512 * e + 368) ((512 * e + 368) / 16) (List.ofFn x) ∧
        SharpWindows (134912 * e + 97024) (1054 * e + 758) (List.ofFn x))).card : ℝ) /
        (Fintype.card α : ℝ) ^ n ≤ δ / 4 + δ / 4 := by
    have := (Nat.cast_le (α := ℝ)).2 hsplitc
    push_cast at this
    calc _ ≤ (((univ.filter fun x : Fin n → α =>
          ¬ Separated (512 * e + 368) ((512 * e + 368) / 16) (List.ofFn x)).card : ℝ) +
          ((univ.filter fun x : Fin n → α =>
            ¬ SharpWindows (134912 * e + 97024) (1054 * e + 758) (List.ofFn x)).card : ℝ)) /
            (Fintype.card α : ℝ) ^ n := div_le_div_of_nonneg_right this hk0.le
      _ ≤ δ / 4 + δ / 4 := by rw [add_div]; linarith
  linarith

end Domains.Biology.ComputationalBiology.CorruptedReadAssembly
