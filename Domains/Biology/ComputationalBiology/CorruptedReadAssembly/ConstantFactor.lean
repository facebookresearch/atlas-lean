/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.CorruptedReadAssembly.Probability

/-!
# Approximate reconstruction with some constant factor (development module)

For an alphabet of at least two letters, `ε ≤ 1/4096` and `δ ∈ (0, 1)`, the greedy decoder with
window `m = 512 e + 368` and threshold `τ = 28 e + 22`, where `e = ⌊ε L⌋₊`, succeeds with
approximation factor `4096` with probability at least `1 - δ` whenever the explicit size
conditions of `one_sub_le_prob_succeeds_greedy` hold.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.CorruptedReadAssembly

open Finset Cslib.Algorithms.Lean

variable {α : Type*}

-- The decoder used for a constant approximation factor.
noncomputable def constantFactorDecoder [DecidableEq α] (ε : ℝ) (L n : ℕ) :
    Multiset (List α) → List α :=
  greedyDecoder (n + 1) (512 * ⌊ε * L⌋₊ + 368) (28 * ⌊ε * L⌋₊ + 22)

-- The error arithmetic of the constant-factor decoder.
theorem ed_le_of_mul_le {L n e d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4096)
    (heL : (e : ℝ) ≤ ε * L) (hεL : 736 ≤ ε * L) (h3 : 3 * (L : ℝ) + 22 ≤ ε * n)
    (h4m : 4 * (512 * e + 368) ≤ L)
    (hmul : (L - 2 * (512 * e + 368)) * d ≤
      (L - 2 * (512 * e + 368)) * (2 * (L + (2 * (6 * e + 6) - 1)) + e) +
        (e + (512 * e + 368)) * n) :
    (d : ℝ) ≤ 4096 * ε * n := by
  obtain ⟨m, hm⟩ : ∃ m, m = 512 * e + 368 := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = L - 2 * m := ⟨_, rfl⟩
  rw [← hm, ← hDdef] at hmul
  rw [← hm] at h4m
  have h2b : 2 * (6 * e + 6) - 1 = 12 * e + 11 := by omega
  rw [h2b] at hmul
  have hDL : D + 2 * m = L := by omega
  have hmR : (m : ℝ) = 512 * e + 368 := by rw [hm]; push_cast; ring
  have hDLR : (D : ℝ) + 2 * m = L := by exact_mod_cast hDL
  have h4mR : 4 * (m : ℝ) ≤ L := by exact_mod_cast h4m
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hL0 : (0 : ℝ) < L := by
    by_contra h
    have : (L : ℝ) ≤ 0 := le_of_not_gt h
    nlinarith
  have hDR : (L : ℝ) / 2 ≤ D := by linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hmulR : (D : ℝ) * d ≤ (D : ℝ) * (2 * ((L : ℝ) + (12 * e + 11)) + e) +
      ((e : ℝ) + m) * n := by
    have := (Nat.cast_le (α := ℝ)).2 hmul
    push_cast at this
    linarith
  have hA : 2 * ((L : ℝ) + (12 * e + 11)) + e ≤ ε * n := by
    have : 25 * (e : ℝ) ≤ L := by nlinarith
    linarith
  have hB : ((e : ℝ) + m) * n ≤ (514 * ε * n) * L := by
    have h1 : ((e : ℝ) + m) ≤ 514 * ε * L := by rw [hmR]; linarith
    calc ((e : ℝ) + m) * n ≤ (514 * ε * L) * n := mul_le_mul_of_nonneg_right h1 hn0
      _ = (514 * ε * n) * L := by ring
  have key : (D : ℝ) * d ≤ (D : ℝ) * (4096 * ε * n) := by
    have hεn : 0 ≤ ε * n := by positivity
    have h514 : 0 ≤ 514 * ε * n := by positivity
    have hL2 : (L : ℝ) ≤ 2 * D := by linarith
    calc (D : ℝ) * d ≤ (D : ℝ) * (ε * n) + (514 * ε * n) * L := by
          have := mul_le_mul_of_nonneg_left hA hD0.le
          linarith
      _ ≤ (D : ℝ) * (ε * n) + (514 * ε * n) * (2 * D) := by
          have := mul_le_mul_of_nonneg_left hL2 h514
          linarith
      _ = (D : ℝ) * (1029 * ε * n) := by ring
      _ ≤ (D : ℝ) * (4096 * ε * n) := by
          apply mul_le_mul_of_nonneg_left _ hD0.le
          nlinarith
  exact le_of_mul_le_mul_left key hD0

-- **Success of the constant-factor decoder at one sequence length.** Under explicit size
-- conditions, the constant-factor decoder succeeds with approximation factor `4096` with
-- probability at least `1 - δ`.
theorem one_sub_le_prob_succeeds_greedy [Fintype α] [DecidableEq α] [Nonempty α]
    (hk : 2 ≤ Fintype.card α) {n L N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4096)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hL1 : 1 ≤ L) (h7 : 7 * L ≤ n) (hεL : 736 ≤ ε * L)
    (h3 : 3 * (L : ℝ) + 22 ≤ ε * n)
    (hcovN : ⌊1 / ε⌋₊ * coverageNumber n L δ ≤ N)
    (hfail : (n : ℝ) ^ 2 / 2 ^ ((512 * ⌊ε * L⌋₊ + 368) / 16) +
      4 * (L : ℝ) ^ 2 * δ ^ 2 /
        ((1 - δ) ^ 2 * ((6 * ⌊ε * L⌋₊ + 6 : ℕ) : ℝ) * ((n - L + 1 : ℕ) : ℝ)) ≤ δ) :
    1 - δ ≤ prob {ω : Outcome α n L N | Succeeds ε 4096 (constantFactorDecoder ε L n) ω} := by
  classical
  obtain ⟨e, he⟩ : ∃ e, e = ⌊ε * L⌋₊ := ⟨_, rfl⟩
  rw [← he] at hfail
  have hεL0 : 0 ≤ ε * L := by positivity
  have heL : (e : ℝ) ≤ ε * L := by rw [he]; exact Nat.floor_le hεL0
  have he1 : ε * L < e + 1 := by rw [he]; exact Nat.lt_floor_add_one _
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hLε : ε * L ≤ L / 4096 := by nlinarith
  have hL4096 : (736 * 4096 : ℝ) ≤ L := by linarith
  have hLn : L ≤ n := by omega
  -- sizes
  have h4m : 4 * (512 * e + 368) ≤ L := by
    have : (4 * (512 * (e : ℝ) + 368)) ≤ L := by linarith
    exact_mod_cast this
  have hbL : 6 * e + 6 ≤ L := by
    have : (6 * (e : ℝ) + 6) ≤ L := by linarith
    exact_mod_cast this
  have hmb : 3 * L ≤ ⌊1 / ε⌋₊ * (6 * e + 6) := by
    have h1ε : (1 : ℝ) / ε - 1 < ⌊1 / ε⌋₊ := Nat.sub_one_lt_floor _
    have hinv : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have hfl : 1 / (2 * ε) ≤ (⌊1 / ε⌋₊ : ℝ) := by
      have : 1 / (2 * ε) = (1 / ε) / 2 := by field_simp
      rw [this]; linarith
    have hb6 : 6 * ε * L < 6 * (e : ℝ) + 6 := by linarith
    have : (3 * L : ℝ) ≤ (⌊1 / ε⌋₊ : ℝ) * (6 * e + 6) := by
      calc (3 * L : ℝ) = 1 / (2 * ε) * (6 * ε * L) := by field_simp; ring
        _ ≤ (⌊1 / ε⌋₊ : ℝ) * (6 * e + 6) := by
          apply mul_le_mul hfl hb6.le (by positivity) (by positivity)
    exact_mod_cast this
  -- the good event implies success
  set S := {ω : Outcome α n L N | Succeeds ε 4096 (constantFactorDecoder ε L n) ω} with hS
  have hgood : ∀ ω : Outcome α n L N,
      Separated (512 * e + 368) ((512 * e + 368) / 16) (List.ofFn ω.1) →
      (¬ ∃ j < (n - L + 1) / (6 * e + 6), ∀ i, ω.2 i ∉ blockStarts (n - L + 1) (6 * e + 6) j) →
      ω ∈ S := by
    intro ω hP hQ R hR
    have hdense : DenseStarts (2 * (6 * e + 6) - 1) ω.2 := by
      by_contra hnd
      exact hQ (exists_forall_notMem_blockStarts_of_not_denseStarts (by omega) hnd)
    have hX : (sequenceOf ω).length = n := List.length_ofFn
    have hcor : ∀ i, (editDistance ((sequenceOf ω).extract (ω.2 i) (ω.2 i + L))
        (R i)).ret.distance ≤ e := by
      intro i
      rw [he]
      exact Nat.le_floor (hR i)
    have hm1 : 512 * e + 368 ≤ L := by omega
    have hm2 : 2 * (512 * e + 368) + 1 ≤ L := by linarith
    have hs1 : 28 * e + 22 + 4 * e ≤ (512 * e + 368) / 16 := by omega
    have hτ1 : 4 * e + 2 * (2 * (6 * e + 6) - 1) ≤ 28 * e + 22 := by omega
    have hg1 : 1 ≤ 2 * (6 * e + 6) - 1 := by omega
    have hg2 : 2 * (6 * e + 6) - 1 ≤ n - L + 1 := by omega
    have hP' : Separated (512 * e + 368) ((512 * e + 368) / 16) (sequenceOf ω) := hP
    have hspec := greedyDecoder_spec (X := sequenceOf ω) (T := ω.2) (r := R)
      hLn hm1 hm2 hcor hX hP' hs1 hτ1 hdense hg1 hg2
    have hdec : constantFactorDecoder ε L n (received R) =
        greedyDecoder (n + 1) (512 * e + 368) (28 * e + 22) (univ.val.map R) := by
      simp only [constantFactorDecoder, he, received]
    show ((editDistance (sequenceOf ω) (constantFactorDecoder ε L n (received R))).ret.distance :
      ℝ) ≤ 4096 * ε * n
    rw [hdec]
    exact ed_le_of_mul_le hε hε1 heL hεL h3 h4m hspec
  have hP := one_sub_add_le_prob S
    (fun x : Fin n → α => Separated (512 * e + 368) ((512 * e + 368) / 16) (List.ofFn x))
    (fun T => ¬ ∃ j < (n - L + 1) / (6 * e + 6), ∀ i, T i ∉ blockStarts (n - L + 1) (6 * e + 6) j)
    hgood
  -- the two failure fractions
  have hk0 : (0 : ℝ) < (Fintype.card α : ℝ) ^ n := by
    have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    positivity
  have hsep := card_filter_not_separated_mul_le (α := α) (n := n) hk
    (m := 512 * e + 368) (by omega)
  have hf1 : ((univ.filter fun x : Fin n → α =>
        ¬ Separated (512 * e + 368) ((512 * e + 368) / 16) (List.ofFn x)).card : ℝ) /
        (Fintype.card α : ℝ) ^ n ≤ (n : ℝ) ^ 2 / 2 ^ ((512 * e + 368) / 16) := by
    rw [div_le_div_iff₀ hk0 (by positivity)]
    have := (Nat.cast_le (α := ℝ)).2 hsep
    push_cast at this
    linarith
  have hcov := le_coverProb_coverageNumber hL1 hLn hδ
  have hblk := card_exists_empty_block_div_le (N' := N) (b := 6 * e + 6) (m := ⌊1 / ε⌋₊)
    hL1 hLn (by omega) (by omega) (by omega) hmb hcovN hδ1 hcov
  have hf2 : ((univ.filter fun T : Fin N → Fin (n - L + 1) => ¬ ¬ ∃ j < (n - L + 1) / (6 * e + 6),
        ∀ i, T i ∉ blockStarts (n - L + 1) (6 * e + 6) j).card : ℝ) /
        ((n - L + 1 : ℕ) : ℝ) ^ N ≤
      4 * (L : ℝ) ^ 2 * δ ^ 2 /
        ((1 - δ) ^ 2 * ((6 * e + 6 : ℕ) : ℝ) * ((n - L + 1 : ℕ) : ℝ)) := by
    simp only [not_not]
    convert hblk using 3
  linarith

end Domains.Biology.ComputationalBiology.CorruptedReadAssembly
