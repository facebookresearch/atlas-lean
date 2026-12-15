/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.DenseStarts
import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.RandomWords
import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.GreedyDecoder
import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.Probability

/-!
# Reconstruction with a fixed factor

Over an alphabet of at least two letters, with `ε ≤ 1/4096` and `δ ∈ (0, 1)`, the greedy decoder
with window `m = 512 e + 368` and threshold `τ = 28 e + 22`, where `e = ⌊ε L⌋₊`, satisfies
`IsApproxReconstruction` with factor `4096`: for each large `n`, its output is within edit
distance `4096 ε n` of the sequence on a set of outcomes of probability at least `1 - δ`. The
empty output covers `ε > 1/4096`, any decoder covers `δ ≥ 1`, and the unique word of each length
covers a one-letter alphabet, which proves the first conjunct of `approximateReconstruction`
with `C = 4096` and `C̄ = 1`. The proof is derived here.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

namespace Domains.Biology.ComputationalBiology.CorruptedReadAssembly

open Finset Cslib.Algorithms.Lean

variable {α : Type*}

-- The decoder used for a constant approximation factor.
private noncomputable def constantFactorDecoder [DecidableEq α] (ε : ℝ) (L n : ℕ) :
    Multiset (List α) → List α :=
  greedyDecoder (n + 1) (512 * ⌊ε * L⌋₊ + 368) (28 * ⌊ε * L⌋₊ + 22)

-- The error arithmetic of the constant-factor decoder.
private theorem ed_le_of_mul_le {L n e d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4096)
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
-- conditions, the outcomes on which the constant-factor decoder achieves factor `4096` have
-- probability at least `1 - δ`.
private theorem one_sub_le_prob_succeeds_greedy [Fintype α] [DecidableEq α] [Nonempty α]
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
    change ((editDistance (sequenceOf ω) (constantFactorDecoder ε L n (received R))).ret.distance :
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

open Filter Topology

-- The read length tends to infinity.
private theorem tendsto_readLength_atTop {Lbar : ℝ} (hL : 0 < Lbar) :
    Tendsto (fun n : ℕ => (readLength Lbar n : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => Lbar * Real.log n + (-1)) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) (hlog.const_mul_atTop hL)
  refine tendsto_atTop_mono (fun n => ?_) h1
  have := Nat.lt_floor_add_one (Lbar * Real.log n)
  simp only [readLength]
  linarith

-- `L² / n → 0` for the read length `L = ⌊L̄ ln n⌋₊`.
private theorem tendsto_readLength_sq_div {Lbar : ℝ} (hL : 0 < Lbar) :
    Tendsto (fun n : ℕ => (readLength Lbar n : ℝ) ^ 2 / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Lbar ^ 2 * (Real.log n ^ 2 / n)) atTop (𝓝 0) := by
    have := h.const_mul (Lbar ^ 2)
    simp only [mul_zero, Function.comp_def, one_mul, add_zero] at this
    exact this
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h2
  have hLle : (readLength Lbar n : ℝ) ≤ Lbar * Real.log n :=
    Nat.floor_le (mul_nonneg hL.le (Real.log_natCast_nonneg n))
  have h0 : (0 : ℝ) ≤ readLength Lbar n := Nat.cast_nonneg _
  have hsq : (readLength Lbar n : ℝ) ^ 2 ≤ Lbar ^ 2 * Real.log n ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ h0 hLle 2
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hsq (Nat.cast_nonneg n)

-- `n ≤ 4 ^ k` once `ln n ≤ k`.
private theorem natCast_le_four_pow {n k : ℕ} (hn : 1 ≤ n) (h : Real.log n ≤ k) :
    (n : ℝ) ≤ 4 ^ k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hn0).symm
    _ ≤ Real.exp k := Real.exp_le_exp.mpr h
    _ = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 4 ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le
        (by have := Real.exp_one_lt_d9; linarith) k

-- The separation failure term: `n² / 2^{32 e + 23} ≤ δ / 2` once `ln n ≤ e + 2` and
-- `2 / δ < 2^{E₀}` with `E₀ ≤ e`.
private theorem fail_term1_le {n e E₀ : ℕ} {δ : ℝ} (hδ : 0 < δ) (hn1 : 1 ≤ n)
    (hlog : Real.log n ≤ (e + 2 : ℕ)) (heE : E₀ ≤ e) (hE₀ : 2 / δ < 2 ^ E₀) :
    (n : ℝ) ^ 2 / 2 ^ (32 * e + 23) ≤ δ / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn4 := natCast_le_four_pow hn1 hlog
  have hn2 : (n : ℝ) ^ 2 ≤ 2 ^ (4 * e + 8) := by
    have h4 : (4 : ℝ) ^ (e + 2) = 2 ^ (2 * (e + 2)) := by
      rw [pow_mul]
      norm_num
    calc (n : ℝ) ^ 2 ≤ ((4 : ℝ) ^ (e + 2)) ^ 2 := pow_le_pow_left₀ hn0.le hn4 2
      _ = 2 ^ (2 * (e + 2) * 2) := by rw [h4, ← pow_mul]
      _ = 2 ^ (4 * e + 8) := by congr 1; ring
  have hp : (0 : ℝ) < 2 ^ (32 * e + 23) := by positivity
  rw [div_le_iff₀ hp]
  have hsplit : (2 : ℝ) ^ (32 * e + 23) = 2 ^ (4 * e + 8) * (2 ^ e * 2 ^ (27 * e + 15)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  have h2e : (2 : ℝ) ^ E₀ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) heE
  have h1 : (1 : ℝ) ≤ 2 ^ (27 * e + 15) := one_le_pow₀ (by norm_num)
  have hδ2 : 2 ≤ δ * 2 ^ E₀ := by
    rw [div_lt_iff₀ hδ] at hE₀
    linarith
  have h2e' : (2 : ℝ) ≤ δ * 2 ^ e := by
    have := mul_le_mul_of_nonneg_left h2e hδ.le
    linarith
  have hone : (1 : ℝ) ≤ δ / 2 * (2 ^ e * 2 ^ (27 * e + 15)) := by
    have h0 : (0 : ℝ) ≤ 2 ^ e := by positivity
    nlinarith
  have h4e : (0 : ℝ) ≤ 2 ^ (4 * e + 8) := by positivity
  rw [hsplit]
  nlinarith

-- The dense-start failure term: at most `δ / 2` once `14 L ≤ n` and
-- `L² / n ≤ (1 - δ)² / (16 δ)`.
private theorem fail_term2_le {n L e : ℕ} {δ c : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hn1 : 1 ≤ n)
    (h14 : 14 * L ≤ n) (h2 : (L : ℝ) ^ 2 / n ≤ c) (hc3 : c ≤ (1 - δ) ^ 2 / (16 * δ)) :
    4 * (L : ℝ) ^ 2 * δ ^ 2 /
      ((1 - δ) ^ 2 * ((6 * e + 6 : ℕ) : ℝ) * ((n - L + 1 : ℕ) : ℝ)) ≤ δ / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1δ : 0 < (1 - δ) ^ 2 := by
    have : 0 < 1 - δ := by linarith
    positivity
  have hb1 : (1 : ℝ) ≤ ((6 * e + 6 : ℕ) : ℝ) := by
    have : 1 ≤ 6 * e + 6 := by omega
    exact_mod_cast this
  have hG : (n : ℝ) / 2 ≤ ((n - L + 1 : ℕ) : ℝ) := by
    have hLn2 : L ≤ n := by omega
    have h14R : 14 * (L : ℝ) ≤ n := by exact_mod_cast h14
    rw [Nat.cast_add, Nat.cast_sub hLn2]
    push_cast
    linarith
  have hGpos : (0 : ℝ) < ((n - L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  rw [div_le_iff₀ (by positivity)]
  have hL2' : (L : ℝ) ^ 2 ≤ c * n := by rwa [div_le_iff₀ hn0] at h2
  have hcδ : c * (16 * δ) ≤ (1 - δ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hc3
    exact hc3
  have hnb : (n : ℝ) / 2 ≤ ((6 * e + 6 : ℕ) : ℝ) * ((n - L + 1 : ℕ) : ℝ) := by
    have := mul_le_mul hb1 hG (by positivity) (by positivity)
    linarith
  calc 4 * (L : ℝ) ^ 2 * δ ^ 2 ≤ 4 * (c * n) * δ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hL2' (sq_nonneg δ)
        nlinarith
    _ = (c * (16 * δ)) * (n / 2) * (δ / 2) := by ring
    _ ≤ (1 - δ) ^ 2 * (n / 2) * (δ / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hcδ (by positivity)
    _ ≤ (1 - δ) ^ 2 * (((6 * e + 6 : ℕ) : ℝ) * ((n - L + 1 : ℕ) : ℝ)) * (δ / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hnb h1δ.le
    _ = δ / 2 * ((1 - δ) ^ 2 * ((6 * e + 6 : ℕ) : ℝ) * ((n - L + 1 : ℕ) : ℝ)) := by ring

-- `ln n ≤ ⌊ε L⌋₊ + 2` for the read length `L = ⌊L̄ ln n⌋₊` when `ε L̄ > 1` and `ε ≤ 1`.
private theorem log_le_floor_add_two {n : ℕ} {ε Lbar : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεLbar : 1 < ε * Lbar) :
    Real.log n ≤ (⌊ε * readLength Lbar n⌋₊ + 2 : ℕ) := by
  have hLlog := Nat.lt_floor_add_one (Lbar * Real.log n)
  have hlog0 := Real.log_natCast_nonneg n
  have he2 := Nat.lt_floor_add_one (ε * readLength Lbar n)
  have hLR : (readLength Lbar n : ℝ) = (⌊Lbar * Real.log n⌋₊ : ℝ) := rfl
  have h1 : Real.log n ≤ ε * Lbar * Real.log n := by nlinarith
  have h2 : ε * (Lbar * Real.log n) < ε * ((readLength Lbar n : ℝ) + 1) := by
    rw [hLR]
    exact mul_lt_mul_of_pos_left hLlog hε
  push_cast
  nlinarith

-- **Constant factor.** For an alphabet of at least two letters, `ε ≤ 1/4096`, `L̄ > 1/ε`,
-- `δ ∈ (0, 1)` and `N_cov / ε < N n` for all large `n`, the constant-factor decoder satisfies
-- `IsApproxReconstruction` with factor `4096`.
private theorem isApproxReconstruction_constantFactor [Fintype α] [DecidableEq α] [Nonempty α]
    (hk : 2 ≤ Fintype.card α) {ε Lbar δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4096)
    (hL : 1 / ε < Lbar) (hδ : 0 < δ) (hδ1 : δ < 1) {N : ℕ → ℕ}
    (hN : ∀ᶠ n in atTop, (coverageNumber n (readLength Lbar n) δ : ℝ) / ε < N n) :
    IsApproxReconstruction α (readLength Lbar) N ε 4096 δ
      (fun n => constantFactorDecoder ε (readLength Lbar n) n) := by
  have hLbar : 0 < Lbar := lt_trans (by positivity) hL
  have hεLbar : 1 < ε * Lbar := by
    rw [div_lt_iff₀ hε] at hL
    linarith
  obtain ⟨E₀, hE₀⟩ := pow_unbounded_of_one_lt (2 / δ) (one_lt_two : (1 : ℝ) < 2)
  set c : ℝ := min (1 / 14) (min (ε / 50) ((1 - δ) ^ 2 / (16 * δ))) with hc
  have hc0 : 0 < c := by
    have : 0 < (1 - δ) ^ 2 / (16 * δ) := by
      have : 0 < 1 - δ := by linarith
      positivity
    simp only [hc, lt_min_iff]
    exact ⟨by norm_num, by positivity, this⟩
  have ev1 : ∀ᶠ n in atTop, ((736 + E₀ + 1) / ε : ℝ) ≤ readLength Lbar n :=
    (tendsto_readLength_atTop hLbar).eventually_ge_atTop _
  have ev2 : ∀ᶠ n in atTop, (readLength Lbar n : ℝ) ^ 2 / n ≤ c :=
    (tendsto_readLength_sq_div hLbar).eventually (ge_mem_nhds hc0)
  filter_upwards [ev1, ev2, eventually_ge_atTop 1, hN] with n h1 h2 hn1 hNn
  have hlog := log_le_floor_add_two (n := n) hε (by linarith) hεLbar
  set L := readLength Lbar n with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hE0 : (0 : ℝ) ≤ E₀ := Nat.cast_nonneg _
  have hεL' : 736 + E₀ + 1 ≤ ε * L := by
    rw [div_le_iff₀ hε] at h1
    linarith
  have hLR1 : (1 : ℝ) ≤ L := by nlinarith
  have hL1 : 1 ≤ L := by exact_mod_cast hLR1
  have hLL : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hLn : (L : ℝ) / n ≤ c :=
    le_trans (div_le_div_of_nonneg_right hLL hn0.le) h2
  have hLn' : (L : ℝ) ≤ c * n := by rwa [div_le_iff₀ hn0] at hLn
  have hc1 : c ≤ 1 / 14 := min_le_left _ _
  have hc2 : c ≤ ε / 50 := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ (1 - δ) ^ 2 / (16 * δ) := (min_le_right _ _).trans (min_le_right _ _)
  have h14R : 14 * (L : ℝ) ≤ n := by nlinarith
  have h14 : 14 * L ≤ n := by exact_mod_cast h14R
  have h7 : 7 * L ≤ n := by omega
  have hεL : 736 ≤ ε * L := by linarith
  have h3 : 3 * (L : ℝ) + 22 ≤ ε * n := by
    have : 25 * (L : ℝ) ≤ ε * n / 2 := by nlinarith
    nlinarith
  have hcovN : ⌊1 / ε⌋₊ * coverageNumber n L δ ≤ N n := by
    have hfl : (⌊1 / ε⌋₊ : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
    have : ((⌊1 / ε⌋₊ * coverageNumber n L δ : ℕ) : ℝ) < N n := by
      push_cast
      calc (⌊1 / ε⌋₊ : ℝ) * coverageNumber n L δ ≤ 1 / ε * coverageNumber n L δ :=
            mul_le_mul_of_nonneg_right hfl (Nat.cast_nonneg _)
        _ = (coverageNumber n L δ : ℝ) / ε := by ring
        _ < N n := hNn
    exact_mod_cast this.le
  refine one_sub_le_prob_succeeds_greedy hk hε hε1 hδ hδ1 hL1 h7 hεL h3 hcovN ?_
  have heE : E₀ ≤ ⌊ε * L⌋₊ := Nat.le_floor (by linarith)
  have hdiv : (512 * ⌊ε * L⌋₊ + 368) / 16 = 32 * ⌊ε * L⌋₊ + 23 := by omega
  rw [hdiv]
  have t1 := fail_term1_le hδ hn1 hlog heE hE₀
  have t2 := fail_term2_le (e := ⌊ε * L⌋₊) hδ hδ1 hn1 h14 h2 hc3
  linarith

universe u

-- **The first conjunct of `approximateReconstruction`**, with `C = 4096` and `C̄ = 1`.
private theorem approximateReconstruction_constantFactor :
    ∃ C Cbar : ℕ → ℝ, ∀ (α : Type u) [Fintype α] [DecidableEq α] [Nonempty α], ∀ ε : ℝ,
      0 < ε → ∀ Lbar : ℝ, Cbar (Fintype.card α) / ε < Lbar → ∀ δ : ℝ, 0 < δ → ∀ N : ℕ → ℕ,
      (∀ᶠ n in atTop, (coverageNumber n (readLength Lbar n) δ : ℝ) / ε < N n) →
      ∃ A, IsApproxReconstruction α (readLength Lbar) N ε (C (Fintype.card α)) δ A := by
  refine ⟨fun _ => 4096, fun _ => 1, ?_⟩
  intro α _ _ _ ε hε Lbar hL δ hδ N hN
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨fun _ _ => [], Eventually.of_forall fun n => ?_⟩
    have : 0 ≤ prob {ω : Outcome α n (readLength Lbar n) (N n) |
        Succeeds ε 4096 (fun _ => []) ω} := by
      unfold prob
      positivity
    linarith
  rw [not_le] at hδ1
  by_cases hε1 : 1 / 4096 < ε
  · exact ⟨_, isApproxReconstruction_nil _ _ (by linarith) hδ.le⟩
  rw [not_lt] at hε1
  by_cases hk : 2 ≤ Fintype.card α
  · exact ⟨_, isApproxReconstruction_constantFactor hk hε hε1 hL hδ hδ1 hN⟩
  · have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨a⟩ := ‹Nonempty α›
    refine ⟨fun n _ => List.replicate n a, Eventually.of_forall fun n => ?_⟩
    have hS : {ω : Outcome α n (readLength Lbar n) (N n) |
        Succeeds ε 4096 (fun _ => List.replicate n a) ω} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω R _ => ?_
      have h1 : ω.1 = fun _ => a := funext fun _ => Subsingleton.elim _ _
      have h2 : sequenceOf ω = List.replicate n a := by
        simp [sequenceOf, h1, List.ofFn_const]
      change ((editDistance (sequenceOf ω) (List.replicate n a)).ret.distance : ℝ) ≤
        4096 * ε * n
      rw [h2, editDistance_self]
      push_cast
      positivity
    rw [hS, prob, Nat.card_univ, Nat.card_eq_fintype_card,
      div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    linarith

end Domains.Biology.ComputationalBiology.CorruptedReadAssembly
