/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import MathlibExt.NumberTheory.ZetaStrideSeriesDirichletEta
public import MathlibExt.NumberTheory.ZetaStrideSeriesTendstoStrideAlternatingSumRiemannZeta

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Ramanujan.Part1Ch8Entry8Digammaseries

/-!
# Digamma, Dirichlet lambda, and higher-power eta stride series

This module proves the remaining stride-sum series representations of Sofo and Choi (2024):
* the general-parameter digamma series for signed stride sums (Theorem 2, equation (24)),
* the digamma series for odd-index combined stride sums (Theorem 3, equation (27)),
* the stride series for the Dirichlet lambda function (Theorem 3, equation (28)),
* the higher-power signed stride series for the Dirichlet eta function (Theorem 5, equation (40)).

## Proof outline

For the digamma identities, reindexing the finite triangle by `m = n - q * j` converts both the
alternating and signed stride sums into row sums whose inner alternating harmonic tails converge
to digamma differences by Ramanujan's Entry 8
(`ramanujan_part1_ch8_entry8_digammaseries_complex_digamma`), with uniform row bounds enabling
dominated convergence for every shift `c > -1`. Averaging the alternating and signed series cancels
even-indexed terms in `m + 1`, yielding the odd-index digamma and Dirichlet lambda identities. The
higher-power Dirichlet eta series follows by finite telescoping with boundary decay controlled by
the harmonic bound on signed stride sums.

## References

* Anthony Sofo and Junesang Choi, *New Series Representations for the Riemann Zeta Function and
  Its Associated Functions*, INTEGERS 24 (2024), Article A45, pp. 1–17.
-/

namespace MetaMathlibExt

open Filter Finset Topology

private theorem lt_strideCutoff_iff {q n j : ℕ} (hq : 0 < q) :
    j < (n + q - 1) / q ↔ q * j < n := by
  rw [← Nat.ceilDiv_eq_add_pred_div]
  simpa only [not_le] using (ceilDiv_le_iff_le_mul (b := n) (c := j) hq).not

private theorem sum_alternating_stride_reindex {q t N : ℕ} (hq : 0 < q) (w : ℕ → ℝ) :
    (∑ n ∈ range N, w n * strideAlternatingSum q t (n + 1)) =
      ∑ m ∈ range N, ((1 : ℝ) ^ m / ((m : ℝ) + 1) ^ t) *
        ∑ j ∈ range ((N - m + q - 1) / q), (-1 : ℝ) ^ j * w (m + q * j) := by
  classical
  simp only [strideAlternatingSum.eq_def, mul_sum, sum_sigma', one_pow]
  refine sum_bij' (fun p _ ↦ ⟨p.1 - q * p.2, p.2⟩) (fun p _ ↦ ⟨p.1 + q * p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, j⟩ h
    simp only [mem_sigma, mem_range, lt_strideCutoff_iff hq] at h ⊢
    omega
  · rintro ⟨m, j⟩ h
    simp only [mem_sigma, mem_range, lt_strideCutoff_iff hq] at h ⊢
    omega
  · rintro ⟨n, j⟩ h
    simp only [mem_sigma, mem_range, lt_strideCutoff_iff hq] at h
    dsimp only
    rw [Nat.sub_add_cancel (by omega : q * j ≤ n)]
  · rintro ⟨m, j⟩ _
    simp
  · rintro ⟨n, j⟩ h
    simp only [mem_sigma, mem_range, lt_strideCutoff_iff hq] at h
    dsimp only
    rw [show n + 1 - q * j = n - q * j + 1 by omega,
      Nat.sub_add_cancel (by omega : q * j ≤ n), Nat.cast_add_one]
    ring

private theorem sum_signed_stride_reindex {q t N : ℕ} (hq : 0 < q) (w : ℕ → ℝ) :
    (∑ n ∈ range N, (-1 : ℝ) ^ n * w n * strideSignedSum q t (n + 1)) =
      ∑ m ∈ range N, ((-1 : ℝ) ^ m / ((m : ℝ) + 1) ^ t) *
        ∑ j ∈ range ((N - m + q - 1) / q), (-1 : ℝ) ^ j * w (m + q * j) := by
  classical
  simp only [strideSignedSum.eq_def, mul_sum, sum_sigma']
  refine sum_bij' (fun p _ ↦ ⟨p.1 - q * p.2, p.2⟩) (fun p _ ↦ ⟨p.1 + q * p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, j⟩ h
    simp only [mem_sigma, mem_range, lt_strideCutoff_iff hq] at h ⊢
    omega
  · rintro ⟨m, j⟩ h
    simp only [mem_sigma, mem_range, lt_strideCutoff_iff hq] at h ⊢
    omega
  · rintro ⟨n, j⟩ h
    simp only [mem_sigma, mem_range, lt_strideCutoff_iff hq] at h
    dsimp only
    rw [Nat.sub_add_cancel (by omega : q * j ≤ n)]
  · rintro ⟨m, j⟩ _
    simp
  · rintro ⟨n, j⟩ h
    simp only [mem_sigma, mem_range, lt_strideCutoff_iff hq] at h
    dsimp only
    have hle : q * j ≤ n := by omega
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ ((q + 1) * j) =
        (-1 : ℝ) ^ (n - q * j) * (-1 : ℝ) ^ j := by
      have hmul : (q + 1) * j = q * j + j := by ring
      rw [← pow_add, ← pow_add,
        show n + (q + 1) * j = (n - q * j + j) + 2 * (q * j) by omega,
        pow_add, pow_mul]
      norm_num
    rw [show n + 1 - q * j = n - q * j + 1 by omega, Nat.sub_add_cancel hle, Nat.cast_add_one]
    calc
      (-1 : ℝ) ^ n * w n * ((-1 : ℝ) ^ ((q + 1) * j) / ((↑(n - q * j) + 1) ^ t))
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ ((q + 1) * j)) *
              (w n / ((↑(n - q * j) + 1) ^ t)) := by ring
      _ = ((-1 : ℝ) ^ (n - q * j) * (-1 : ℝ) ^ j) *
            (w n / ((↑(n - q * j) + 1) ^ t)) := by rw [hsign]
      _ = (-1 : ℝ) ^ (n - q * j) / (↑(n - q * j) + 1) ^ t * ((-1 : ℝ) ^ j * w n) := by ring

private theorem norm_sum_alternating_reciprocal_le {a : ℝ} (ha : 0 < a) (q K : ℕ) :
    ‖∑ j ∈ range K, (-1 : ℝ) ^ j * (1 / (a + q * (j : ℝ)))‖ ≤ 2 * (1 / a) := by
  cases K with
  | zero =>
    simpa only [range_zero, sum_empty, norm_zero] using (show 0 ≤ 2 * (1 / a) by positivity)
  | succ k =>
    let f (j : ℕ) : ℝ := 1 / (a + q * (j : ℝ))
    change ‖∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * f j‖ ≤ 2 * (1 / a)
    have hanti : Antitone f := by
      intro i j hij
      dsimp [f]
      gcongr
    calc
      _ = ‖(-1 : ℝ) ^ k * ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * f (k - j)‖ := by
        rw [← sum_range_reflect (fun j ↦ (-1 : ℝ) ^ j * f j) (k + 1), mul_sum]
        congr 1
        refine sum_congr rfl fun j hj ↦ ?_
        have h : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [show k + 1 - 1 - j = k - j by omega, ← mul_assoc, ← pow_add,
          show k + j = (k - j) + 2 * j by omega, pow_add]
        simp
      _ ≤ 2 * (1 / a) := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        simpa [f] using norm_sum_range_neg_one_pow_mul_le_two_mul (fun j ↦ f (k - j)) k
          (fun j _ ↦ by dsimp [f]; positivity) (fun j _ ↦ hanti (by omega))

open MathlibExt.Analysis.Ramanujan.Part1Ch8.Entry8Digammaseries in
private theorem tendsto_sum_alternating_reciprocal {a : ℝ} (ha : 0 < a) {q : ℕ} (hq : 0 < q) :
    Tendsto (fun K : ℕ ↦ (↑(∑ j ∈ range K, (-1 : ℝ) ^ j * (1 / (a + q * (j : ℝ)))) : ℂ))
      atTop (𝓝 ((Complex.digamma ((↑a + q) / (2 * q)) -
        Complex.digamma (↑a / (2 * q))) / (2 * q))) := by
  have hq₀ : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hden (j : ℕ) : (a : ℂ) - q + q * ((j + 1 : ℕ) : ℂ) = a + q * (j : ℂ) := by
    push_cast
    ring
  have hne (j : ℕ) : (a : ℂ) - q + q * ((j + 1 : ℕ) : ℂ) ≠ 0 := by
    rw [hden]
    exact_mod_cast (show a + (q : ℝ) * (j : ℝ) ≠ 0 by positivity)
  have h := ramanujan_part1_ch8_entry8_digammaseries_complex_digamma ((a : ℂ) - q) q hq₀ hne
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff] at h
  rw [show (a : ℂ) - q + 2 * q = a + q by ring, sub_add_cancel] at h
  simpa only [Function.comp_def, chapter8Entry8Term.eq_def, hden, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast, mul_one_div] using h

private theorem tendsto_and_summable_row_sum (q t : ℕ) (hq : 0 < q) (ht : 0 < t)
    (c : ℝ) (hc : -1 < c) (s : ℝ) (hs : ‖s‖ ≤ 1) :
    Tendsto (fun N : ℕ ↦ (↑(∑ m ∈ range N, (s ^ m / ((m : ℝ) + 1) ^ t) *
        ∑ j ∈ range ((N - m + q - 1) / q),
          (-1 : ℝ) ^ j * (1 / (((m + q * j : ℕ) : ℝ) + 1 + c))) : ℂ))
      atTop
      (𝓝 ((∑' m : ℕ, (s : ℂ) ^ m / ((m : ℂ) + 1) ^ t *
        (Complex.digamma (((m : ℂ) + 1 + ↑c + q) / (2 * q)) -
          Complex.digamma (((m : ℂ) + 1 + ↑c) / (2 * q)))) / (2 * q))) ∧
    Summable (fun m : ℕ ↦ (s : ℂ) ^ m / ((m : ℂ) + 1) ^ t *
      (Complex.digamma (((m : ℂ) + 1 + ↑c + q) / (2 * q)) -
        Complex.digamma (((m : ℂ) + 1 + ↑c) / (2 * q)))) := by
  let δ : ℝ := min 1 (1 + c)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ_le (m : ℕ) : δ * ((m : ℝ) + 1) ≤ (m : ℝ) + 1 + c := by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ ≤ 1 + c := min_le_right _ _
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hm_pos (m : ℕ) : 0 < (m : ℝ) + 1 + c :=
    lt_of_lt_of_le (by positivity) (hδ_le m)
  let row (N m : ℕ) : ℝ := (s ^ m / ((m : ℝ) + 1) ^ t) *
    ∑ j ∈ range ((N - m + q - 1) / q),
      (-1 : ℝ) ^ j * (1 / (((m + q * j : ℕ) : ℝ) + 1 + c))
  let G (m : ℕ) : ℂ := (s : ℂ) ^ m / ((m : ℂ) + 1) ^ t *
    (Complex.digamma (((m : ℂ) + 1 + ↑c + q) / (2 * q)) -
      Complex.digamma (((m : ℂ) + 1 + ↑c) / (2 * q)))
  let g (m : ℕ) : ℂ := (s : ℂ) ^ m / ((m : ℂ) + 1) ^ t *
    ((Complex.digamma (((m : ℂ) + 1 + ↑c + q) / (2 * q)) -
      Complex.digamma (((m : ℂ) + 1 + ↑c) / (2 * q))) / (2 * q))
  have hw (m j : ℕ) :
      1 / (((m + q * j : ℕ) : ℝ) + 1 + c) = 1 / (((m : ℝ) + 1 + c) + q * (j : ℝ)) := by
    simp only [Nat.cast_add, Nat.cast_mul]
    congr 1
    ring
  have hsum : Summable (fun m : ℕ ↦ (2 / δ) * (1 / ((m : ℝ) + 1) ^ (t + 1))) := by
    have hs' := Real.summable_one_div_nat_pow.mpr (show 1 < t + 1 by omega)
    simpa only [Nat.cast_add_one] using ((summable_nat_add_iff 1).mpr hs').mul_left (2 / δ)
  have hlim (m : ℕ) : Tendsto (fun N : ℕ ↦ (↑(row N m) : ℂ)) atTop (𝓝 (g m)) := by
    have htop : Tendsto (fun N : ℕ ↦ (N - m + q - 1) / q) atTop atTop := by
      refine tendsto_atTop.2 fun k ↦ ?_
      filter_upwards [eventually_ge_atTop (m + k * q)] with N hN
      exact (Nat.le_div_iff_mul_le hq).2 (by omega)
    have h := tendsto_sum_alternating_reciprocal (hm_pos m) hq
    simpa only [row, hw, g, Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow] using (h.comp htop).const_mul ((s : ℂ) ^ m / ((m : ℂ) + 1) ^ t)
  have hbound (N m : ℕ) : ‖(↑(row N m) : ℂ)‖ ≤ (2 / δ) * (1 / ((m : ℝ) + 1) ^ (t + 1)) := by
    rw [Complex.norm_real]
    simp only [row, hw, norm_mul, norm_div, norm_pow,
      Real.norm_of_nonneg (show 0 ≤ (m : ℝ) + 1 by positivity)]
    have hs_pow : ‖s‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg s) hs
    have h1 : ‖s‖ ^ m / ((m : ℝ) + 1) ^ t ≤ 1 / ((m : ℝ) + 1) ^ t :=
      div_le_div_of_nonneg_right hs_pow (by positivity)
    have h2 : 1 / ((m : ℝ) + 1 + c) ≤ (1 / δ) * (1 / ((m : ℝ) + 1)) := by
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) (hδ_le m)
    calc
      _ ≤ (1 / ((m : ℝ) + 1) ^ t) * (2 * (1 / ((m : ℝ) + 1 + c))) :=
        mul_le_mul h1 (norm_sum_alternating_reciprocal_le (hm_pos m) _ _) (norm_nonneg _)
          (by positivity)
      _ ≤ (1 / ((m : ℝ) + 1) ^ t) * (2 * ((1 / δ) * (1 / ((m : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)
      _ = (2 / δ) * (1 / ((m : ℝ) + 1) ^ (t + 1)) := by
        rw [show (1 / ((m : ℝ) + 1) ^ t) * (2 * ((1 / δ) * (1 / ((m : ℝ) + 1)))) =
            (2 / δ) * (1 / ((m : ℝ) + 1) ^ t * (1 / ((m : ℝ) + 1))) by ring,
          one_div_mul_one_div, ← pow_succ]
  have htend := tendsto_tsum_of_dominated_convergence hsum hlim (Eventually.of_forall hbound)
  have htsum (N : ℕ) : (∑' m : ℕ, (↑(row N m) : ℂ)) = (↑(∑ m ∈ range N, row N m) : ℂ) := by
    rw [tsum_eq_sum (s := range N), Complex.ofReal_sum]
    intro m hm
    have hm' : N ≤ m := Nat.le_of_not_gt (fun h ↦ hm (mem_range.mpr h))
    simp [row, Nat.sub_eq_zero_of_le hm', Nat.div_eq_of_lt (show q - 1 < q by omega)]
  have hg_sum : Summable g := hsum.of_norm_bounded fun m ↦
    le_of_tendsto (hlim m).norm (Eventually.of_forall fun N ↦ hbound N m)
  have hq2 : (2 : ℂ) * (q : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hq.ne')
  have hG_sum : Summable G := by
    refine (hg_sum.mul_right (2 * (q : ℂ))).congr fun m ↦ ?_
    dsimp [g, G]
    rw [← mul_div_assoc, div_mul_cancel₀ _ hq2]
  have htend' := htend.congr htsum
  exact ⟨by simpa only [row, g, ← mul_div_assoc, tsum_div_const] using htend', hG_sum⟩

private theorem tendsto_strideAlternating_reciprocal (q t : ℕ) (hq : 0 < q) (ht : 0 < t)
    (c : ℝ) (hc : -1 < c) :
    Tendsto (fun N : ℕ ↦ (↑(∑ n ∈ range N,
      (1 / ((n : ℝ) + 1 + c)) * strideAlternatingSum q t (n + 1)) : ℂ))
      atTop
      (𝓝 ((∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ t *
        (Complex.digamma (((n : ℂ) + 1 + ↑c + q) / (2 * q)) -
          Complex.digamma (((n : ℂ) + 1 + ↑c) / (2 * q)))) / (2 * q))) ∧
    Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ t *
      (Complex.digamma (((n : ℂ) + 1 + ↑c + q) / (2 * q)) -
        Complex.digamma (((n : ℂ) + 1 + ↑c) / (2 * q)))) := by
  have h := tendsto_and_summable_row_sum q t hq ht c hc 1 (by simp)
  simp only [Complex.ofReal_one, one_pow] at h
  refine ⟨h.1.congr fun N ↦ ?_, h.2⟩
  rw [sum_alternating_stride_reindex hq (fun n ↦ 1 / ((n : ℝ) + 1 + c))]
  simp only [one_pow]

private theorem tendsto_strideSigned_reciprocal (q t : ℕ) (hq : 0 < q) (ht : 0 < t)
    (c : ℝ) (hc : -1 < c) :
    Tendsto (fun N : ℕ ↦ (↑(∑ n ∈ range N,
      (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1 + c)) * strideSignedSum q t (n + 1)) : ℂ))
      atTop
      (𝓝 ((∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
        (Complex.digamma (((n : ℂ) + 1 + ↑c + q) / (2 * q)) -
          Complex.digamma (((n : ℂ) + 1 + ↑c) / (2 * q)))) / (2 * q))) ∧
    Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
      (Complex.digamma (((n : ℂ) + 1 + ↑c + q) / (2 * q)) -
        Complex.digamma (((n : ℂ) + 1 + ↑c) / (2 * q)))) := by
  have h := tendsto_and_summable_row_sum q t hq ht c hc (-1) (by simp)
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at h
  refine ⟨h.1.congr fun N ↦ ?_, h.2⟩
  rw [sum_signed_stride_reindex hq (fun n ↦ 1 / ((n : ℝ) + 1 + c))]

private theorem tsum_add_neg_one_pow_div_two_complex {f : ℕ → ℂ} (hf : Summable f)
    (hf_alt : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * f n)) :
    ((∑' n : ℕ, f n) + ∑' n : ℕ, (-1 : ℂ) ^ n * f n) / 2 = ∑' k : ℕ, f (2 * k) := by
  rw [← hf.tsum_add hf_alt, ← tsum_div_const]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp at h; omega
  have hsupp : Function.support (fun n : ℕ ↦ (f n + (-1 : ℂ) ^ n * f n) / 2) ⊆
      Set.range (fun k : ℕ ↦ 2 * k) := by
    intro n hn
    by_contra hnot
    have hodd : Odd n := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ hnot ⟨k, by dsimp; omega⟩
    apply hn
    dsimp
    rw [hodd.neg_one_pow]
    ring
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun k ↦ ?_
  rw [(even_two_mul k).neg_one_pow]
  ring

private theorem tsum_add_neg_one_pow_div_two_real {f : ℕ → ℝ} (hf : Summable f)
    (hf_alt : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * f n)) :
    ((∑' n : ℕ, f n) + ∑' n : ℕ, (-1 : ℝ) ^ n * f n) / 2 = ∑' k : ℕ, f (2 * k) := by
  rw [← hf.tsum_add hf_alt, ← tsum_div_const]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp at h; omega
  have hsupp : Function.support (fun n : ℕ ↦ (f n + (-1 : ℝ) ^ n * f n) / 2) ⊆
      Set.range (fun k : ℕ ↦ 2 * k) := by
    intro n hn
    by_contra hnot
    have hodd : Odd n := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ hnot ⟨k, by dsimp; omega⟩
    apply hn
    dsimp
    rw [hodd.neg_one_pow]
    ring
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun k ↦ ?_
  rw [(even_two_mul k).neg_one_pow]
  ring

private theorem norm_strideSignedSum_le_harmonic_local {q t : ℕ} (hq : 0 < q) (ht : 0 < t)
    (n : ℕ) : ‖strideSignedSum q t (n + 1)‖ ≤ (harmonic (n + 1) : ℝ) := by
  have hterm (m : ℕ) : 1 / ((m + 1 : ℕ) : ℝ) ^ t ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by
    rw [← one_div]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    simpa only [pow_one] using pow_le_pow_right₀ (Nat.one_le_cast.mpr (Nat.succ_pos m)) ht
  have hmono : Monotone harmonic := monotone_nat_of_le_succ fun k ↦ by
    rw [harmonic_succ]
    exact le_add_of_nonneg_right (by positivity)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    by_cases hnq : n + 1 ≤ q
    · rw [strideSignedSum_of_le (Nat.succ_pos n) hnq, Real.norm_of_nonneg (by positivity)]
      have hn : 0 ≤ harmonic n := by simpa only [harmonic_zero] using hmono (Nat.zero_le n)
      exact (hterm n).trans (le_add_of_nonneg_left (by exact_mod_cast hn))
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + q := ⟨n - q, by omega⟩
      have hn : m + 1 + q = n + 1 := by omega
      have hs := strideSignedSum_add (t := t) hq (Nat.succ_pos m)
      rw [hn] at hs
      rw [hs]
      calc
        _ ≤ ‖(1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ t‖ +
            ‖(-1 : ℝ) ^ (q + 1) * strideSignedSum q t (m + 1)‖ := norm_add_le _ _
        _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ + (harmonic n : ℝ) := by
          rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_pow, norm_neg, norm_one,
            one_pow, one_mul]
          exact add_le_add (hterm n) ((ih m (by omega)).trans (by
            exact_mod_cast hmono (show m + 1 ≤ n by omega)))
        _ = _ := add_comm ..

@[expose] public section

/-- **Digamma series for the signed stride sum.** Let $q \ge 1$ and $t \ge 1$ be integers, let
$a$ be a real number with $-1 \le a < 1$, let $T_{q,t}$ denote the signed stride sum and $\psi$
the digamma function. As $N \to \infty$, the partial sums
$$
\sum_{n=1}^{N} (-1)^{n+1} \frac{2n + q}{(n + a + 1)(n - a - 1 + q)} \, T_{q,t}(n)
$$
converge to
$$
\frac{1}{2q} \sum_{n=1}^{\infty} \frac{(-1)^{n+1}}{n^t}
\left[\psi\left(\frac{n+a+1+q}{2q}\right) - \psi\left(\frac{n+a+1}{2q}\right)\right] +
\frac{1}{2q} \sum_{n=1}^{\infty} \frac{(-1)^{n+1}}{n^t}
\left[\psi\left(\frac{n-a-1+2q}{2q}\right) - \psi\left(\frac{n-a-1+q}{2q}\right)\right].
$$

The first series converges only conditionally, while the two digamma series converge
absolutely.

Source: Anthony Sofo and Junesang Choi, *New Series Representations for the Riemann Zeta
Function and Its Associated Functions*, INTEGERS 24 (2024), Article A45, Theorem 2,
equation (24). -/
public theorem tendsto_strideSignedSum_digamma (q t : ℕ) (hq : 0 < q) (ht : 0 < t)
    (a : ℝ) (ha : -1 ≤ a) (ha' : a < 1) :
    Tendsto (fun N : ℕ => ((∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (2 * ((n : ℝ) + 1) + q) /
          (((n : ℝ) + 1 + a + 1) * ((n : ℝ) + 1 - a - 1 + q)) *
            strideSignedSum q t (n + 1) : ℝ) : ℂ))
      atTop (𝓝 ((∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
          (Complex.digamma (((n : ℂ) + 1 + a + 1 + q) / (2 * q)) -
            Complex.digamma (((n : ℂ) + 1 + a + 1) / (2 * q)))) / (2 * q) +
        (∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
          (Complex.digamma (((n : ℂ) + 1 - a - 1 + 2 * q) / (2 * q)) -
            Complex.digamma (((n : ℂ) + 1 - a - 1 + q) / (2 * q)))) / (2 * q))) := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h := (tendsto_strideSigned_reciprocal q t hq ht (a + 1) (by linarith)).1.add
    (tendsto_strideSigned_reciprocal q t hq ht ((q : ℝ) - a - 1) (by linarith)).1
  have h₁ (x : ℂ) : x + ((a : ℂ) + 1) = x + a + 1 := by ring
  have h₂ (x : ℂ) : x + ((q : ℂ) - a - 1) = x - a - 1 + q := by ring
  have h₃ (x : ℂ) : x - a - 1 + (q : ℂ) + q = x - a - 1 + 2 * q := by ring
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_natCast, h₁, h₂, h₃] at h
  refine h.congr fun N ↦ ?_
  rw [← Complex.ofReal_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd1 : 0 < (n : ℝ) + 1 + a + 1 := by linarith
  have hd2 : 0 < (n : ℝ) + 1 - a - 1 + q := by linarith
  rw [show (n : ℝ) + 1 + (a + 1) = (n : ℝ) + 1 + a + 1 by ring,
    show (n : ℝ) + 1 + ((q : ℝ) - a - 1) = (n : ℝ) + 1 - a - 1 + q by ring]
  have hpf : 1 / ((n : ℝ) + 1 + a + 1) + 1 / ((n : ℝ) + 1 - a - 1 + q) =
      (2 * ((n : ℝ) + 1) + q) / (((n : ℝ) + 1 + a + 1) * ((n : ℝ) + 1 - a - 1 + q)) := by
    rw [div_add_div 1 1 hd1.ne' hd2.ne']
    congr 1
    ring
  calc
    (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1 + a + 1)) * strideSignedSum q t (n + 1) +
        (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1 - a - 1 + q)) * strideSignedSum q t (n + 1)
        = (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1 + a + 1) + 1 / ((n : ℝ) + 1 - a - 1 + q)) *
            strideSignedSum q t (n + 1) := by ring
    _ = (-1 : ℝ) ^ n * (2 * ((n : ℝ) + 1) + q) /
          (((n : ℝ) + 1 + a + 1) * ((n : ℝ) + 1 - a - 1 + q)) *
            strideSignedSum q t (n + 1) := by rw [hpf]; ring

/-- **Digamma identity for stride sums over odd indices.** Let $q, t \ge 1$ be integers, let
$a$ be a real number with $-1 \le a < 1$, let $S_{q,t}(n)$ denote the alternating stride sum and
$T_{q,t}(n)$ the signed stride sum, and let $\psi$ be the digamma function. Then the partial sums
$$\sum_{n=1}^{N} \frac{2n+q}{2(n+a+1)(n-a-1+q)} \bigl(S_{q,t}(n) + (-1)^{n+1} T_{q,t}(n)\bigr)$$
converge, as $N \to \infty$, to
$$\frac{1}{2q} \sum_{n \ge 1} \frac{1}{(2n-1)^t}
\Bigl[\psi\Bigl(\frac{2n+a+q}{2q}\Bigr) - \psi\Bigl(\frac{2n+a}{2q}\Bigr)\Bigr] +
\frac{1}{2q} \sum_{n \ge 1} \frac{1}{(2n-1)^t}
\Bigl[\psi\Bigl(\frac{2n-a-2+2q}{2q}\Bigr) - \psi\Bigl(\frac{2n-a-2+q}{2q}\Bigr)\Bigr].$$

Deviation: the paper prints the factor $2$ where this statement has $1/2$; as printed the
series sums to four times this limit (for $q = t = 1$ and $a = -1$: $4\lambda(2) \approx 4.935$
against $\lambda(2) = \pi^2/8 \approx 1.234$, where $\lambda(s) = \sum_{n \ge 0} (2n+1)^{-s}$
is the Dirichlet lambda function). With $1/2$ the identity checks numerically for several
$(a, q, t)$, and at $a = -1$ it is the stride series for $\lambda(t+1)$, half the sum of the
paper's series (9) for $\zeta(t+1)$ and (25) for $\eta(t+1)$.

Source: Anthony Sofo and Junesang Choi, *New Series Representations for the Riemann Zeta
Function and Its Associated Functions*, INTEGERS 24 (2024), Article A45, Theorem 3,
equation (27) (`integers-2024-A45-thm-3`). -/
public theorem tendsto_strideSums_digamma_odd (q t : ℕ) (hq : 0 < q) (ht : 0 < t)
    (a : ℝ) (ha : -1 ≤ a) (ha' : a < 1) :
    Tendsto (fun N : ℕ => ((∑ n ∈ Finset.range N,
        (2 * ((n : ℝ) + 1) + q) /
          (2 * (((n : ℝ) + 1 + a + 1) * ((n : ℝ) + 1 - a - 1 + q))) *
            (strideAlternatingSum q t (n + 1) + (-1 : ℝ) ^ n * strideSignedSum q t (n + 1)) :
          ℝ) : ℂ))
      atTop (𝓝 ((∑' n : ℕ, 1 / (2 * ((n : ℂ) + 1) - 1) ^ t *
          (Complex.digamma ((2 * ((n : ℂ) + 1) + a + q) / (2 * q)) -
            Complex.digamma ((2 * ((n : ℂ) + 1) + a) / (2 * q)))) / (2 * q) +
        (∑' n : ℕ, 1 / (2 * ((n : ℂ) + 1) - 1) ^ t *
          (Complex.digamma ((2 * ((n : ℂ) + 1) - a - 2 + 2 * q) / (2 * q)) -
            Complex.digamma ((2 * ((n : ℂ) + 1) - a - 2 + q) / (2 * q)))) / (2 * q))) := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hA1 := tendsto_strideAlternating_reciprocal q t hq ht (a + 1) (by linarith)
  have hA2 := tendsto_strideAlternating_reciprocal q t hq ht ((q : ℝ) - a - 1) (by linarith)
  have hS1 := tendsto_strideSigned_reciprocal q t hq ht (a + 1) (by linarith)
  have hS2 := tendsto_strideSigned_reciprocal q t hq ht ((q : ℝ) - a - 1) (by linarith)
  have hsum := ((hA1.1.add hA2.1).add (hS1.1.add hS2.1)).div_const (2 : ℂ)
  have hlim_eq :
      (((∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ t *
            (Complex.digamma (((n : ℂ) + 1 + ↑(a + 1) + q) / (2 * q)) -
              Complex.digamma (((n : ℂ) + 1 + ↑(a + 1)) / (2 * q)))) / (2 * q) +
          (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ t *
            (Complex.digamma (((n : ℂ) + 1 + ↑((q : ℝ) - a - 1) + q) / (2 * q)) -
              Complex.digamma (((n : ℂ) + 1 + ↑((q : ℝ) - a - 1)) / (2 * q)))) / (2 * q)) +
        ((∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
            (Complex.digamma (((n : ℂ) + 1 + ↑(a + 1) + q) / (2 * q)) -
              Complex.digamma (((n : ℂ) + 1 + ↑(a + 1)) / (2 * q)))) / (2 * q) +
          (∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
            (Complex.digamma (((n : ℂ) + 1 + ↑((q : ℝ) - a - 1) + q) / (2 * q)) -
              Complex.digamma (((n : ℂ) + 1 + ↑((q : ℝ) - a - 1)) / (2 * q)))) / (2 * q))) / 2 =
      (∑' n : ℕ, 1 / (2 * ((n : ℂ) + 1) - 1) ^ t *
          (Complex.digamma ((2 * ((n : ℂ) + 1) + a + q) / (2 * q)) -
            Complex.digamma ((2 * ((n : ℂ) + 1) + a) / (2 * q)))) / (2 * q) +
        (∑' n : ℕ, 1 / (2 * ((n : ℂ) + 1) - 1) ^ t *
          (Complex.digamma ((2 * ((n : ℂ) + 1) - a - 2 + 2 * q) / (2 * q)) -
            Complex.digamma ((2 * ((n : ℂ) + 1) - a - 2 + q) / (2 * q)))) / (2 * q) := by
    have havg1 :
        ((∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ t *
            (Complex.digamma (((n : ℂ) + 1 + ↑(a + 1) + q) / (2 * q)) -
              Complex.digamma (((n : ℂ) + 1 + ↑(a + 1)) / (2 * q)))) +
          ∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
            (Complex.digamma (((n : ℂ) + 1 + ↑(a + 1) + q) / (2 * q)) -
              Complex.digamma (((n : ℂ) + 1 + ↑(a + 1)) / (2 * q)))) / 2 =
        ∑' k : ℕ, 1 / (2 * ((k : ℂ) + 1) - 1) ^ t *
          (Complex.digamma ((2 * ((k : ℂ) + 1) + a + q) / (2 * q)) -
            Complex.digamma ((2 * ((k : ℂ) + 1) + a) / (2 * q))) := by
      have hS1' : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * (1 / ((n : ℂ) + 1) ^ t *
          (Complex.digamma (((n : ℂ) + 1 + ↑(a + 1) + q) / (2 * q)) -
            Complex.digamma (((n : ℂ) + 1 + ↑(a + 1)) / (2 * q))))) :=
        hS1.2.congr fun n ↦ by ring
      have hev := tsum_add_neg_one_pow_div_two_complex hA1.2 hS1'
      have hcongr :
          (∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
            (Complex.digamma (((n : ℂ) + 1 + ↑(a + 1) + q) / (2 * q)) -
              Complex.digamma (((n : ℂ) + 1 + ↑(a + 1)) / (2 * q)))) =
          ∑' n : ℕ, (-1 : ℂ) ^ n * (1 / ((n : ℂ) + 1) ^ t *
            (Complex.digamma (((n : ℂ) + 1 + ↑(a + 1) + q) / (2 * q)) -
              Complex.digamma (((n : ℂ) + 1 + ↑(a + 1)) / (2 * q)))) :=
        tsum_congr fun n ↦ by ring
      rw [hcongr, hev]
      refine tsum_congr fun k ↦ ?_
      push_cast
      have h1 : (2 : ℂ) * (k : ℂ) + 1 = 2 * ((k : ℂ) + 1) - 1 := by ring
      have h2 : (2 : ℂ) * (k : ℂ) + 1 + (a + 1) + q = 2 * ((k : ℂ) + 1) + a + q := by ring
      have h3 : (2 : ℂ) * (k : ℂ) + 1 + (a + 1) = 2 * ((k : ℂ) + 1) + a := by ring
      rw [h2, h3, h1]
    have havg2 :
        ((∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ t *
            (Complex.digamma (((n : ℂ) + 1 + ↑((q : ℝ) - a - 1) + q) / (2 * q)) -
              Complex.digamma (((n : ℂ) + 1 + ↑((q : ℝ) - a - 1)) / (2 * q)))) +
          ∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
            (Complex.digamma (((n : ℂ) + 1 + ↑((q : ℝ) - a - 1) + q) / (2 * q)) -
              Complex.digamma (((n : ℂ) + 1 + ↑((q : ℝ) - a - 1)) / (2 * q)))) / 2 =
        ∑' k : ℕ, 1 / (2 * ((k : ℂ) + 1) - 1) ^ t *
          (Complex.digamma ((2 * ((k : ℂ) + 1) - a - 2 + 2 * q) / (2 * q)) -
            Complex.digamma ((2 * ((k : ℂ) + 1) - a - 2 + q) / (2 * q))) := by
      have hS2' : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * (1 / ((n : ℂ) + 1) ^ t *
          (Complex.digamma (((n : ℂ) + 1 + ↑((q : ℝ) - a - 1) + q) / (2 * q)) -
            Complex.digamma (((n : ℂ) + 1 + ↑((q : ℝ) - a - 1)) / (2 * q))))) :=
        hS2.2.congr fun n ↦ by ring
      have hev := tsum_add_neg_one_pow_div_two_complex hA2.2 hS2'
      have hcongr :
          (∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
            (Complex.digamma (((n : ℂ) + 1 + ↑((q : ℝ) - a - 1) + q) / (2 * q)) -
              Complex.digamma (((n : ℂ) + 1 + ↑((q : ℝ) - a - 1)) / (2 * q)))) =
          ∑' n : ℕ, (-1 : ℂ) ^ n * (1 / ((n : ℂ) + 1) ^ t *
            (Complex.digamma (((n : ℂ) + 1 + ↑((q : ℝ) - a - 1) + q) / (2 * q)) -
              Complex.digamma (((n : ℂ) + 1 + ↑((q : ℝ) - a - 1)) / (2 * q)))) :=
        tsum_congr fun n ↦ by ring
      rw [hcongr, hev]
      refine tsum_congr fun k ↦ ?_
      push_cast
      have h1 : (2 : ℂ) * (k : ℂ) + 1 = 2 * ((k : ℂ) + 1) - 1 := by ring
      have h2 : (2 : ℂ) * (k : ℂ) + 1 + ((q : ℂ) - a - 1) + q =
          2 * ((k : ℂ) + 1) - a - 2 + 2 * q := by ring
      have h3 : (2 : ℂ) * (k : ℂ) + 1 + ((q : ℂ) - a - 1) =
          2 * ((k : ℂ) + 1) - a - 2 + q := by ring
      rw [h2, h3, h1]
    rw [← havg1, ← havg2]
    ring
  rw [hlim_eq] at hsum
  refine hsum.congr fun N ↦ ?_
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h2, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_add,
    ← Complex.ofReal_div]
  congr 1
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun n _ ↦ ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd1 : 0 < (n : ℝ) + 1 + a + 1 := by linarith
  have hd2 : 0 < (n : ℝ) + 1 - a - 1 + q := by linarith
  rw [show (n : ℝ) + 1 + (a + 1) = (n : ℝ) + 1 + a + 1 by ring,
    show (n : ℝ) + 1 + ((q : ℝ) - a - 1) = (n : ℝ) + 1 - a - 1 + q by ring]
  have hpf : 1 / ((n : ℝ) + 1 + a + 1) + 1 / ((n : ℝ) + 1 - a - 1 + q) =
      (2 * ((n : ℝ) + 1) + q) / (((n : ℝ) + 1 + a + 1) * ((n : ℝ) + 1 - a - 1 + q)) := by
    rw [div_add_div 1 1 hd1.ne' hd2.ne']
    congr 1
    ring
  calc
    (1 / ((n : ℝ) + 1 + a + 1) * strideAlternatingSum q t (n + 1) +
        1 / ((n : ℝ) + 1 - a - 1 + q) * strideAlternatingSum q t (n + 1) +
        ((-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1 + a + 1)) * strideSignedSum q t (n + 1) +
          (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1 - a - 1 + q)) * strideSignedSum q t (n + 1))) / 2
        = (1 / ((n : ℝ) + 1 + a + 1) + 1 / ((n : ℝ) + 1 - a - 1 + q)) / 2 *
            (strideAlternatingSum q t (n + 1) +
              (-1 : ℝ) ^ n * strideSignedSum q t (n + 1)) := by ring
    _ = (2 * ((n : ℝ) + 1) + q) /
          (2 * (((n : ℝ) + 1 + a + 1) * ((n : ℝ) + 1 - a - 1 + q))) *
            (strideAlternatingSum q t (n + 1) +
              (-1 : ℝ) ^ n * strideSignedSum q t (n + 1)) := by
      rw [hpf]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- **Stride series for the Dirichlet lambda function.** Let $q, t \ge 1$ be integers, and let
$S_{q,t}(n)$ denote the alternating stride sum and $T_{q,t}(n)$ the signed stride sum. Then the
partial sums
$$\sum_{n=1}^{N} \frac{2n+q}{2n(n+q)} \bigl(S_{q,t}(n) + (-1)^{n+1} T_{q,t}(n)\bigr)$$
converge, as $N \to \infty$, to $\lambda(t+1)$, where $\lambda(s) = \sum_{n \ge 0} (2n+1)^{-s}$ is
the Dirichlet lambda function. The series is half the sum of the paper's series (9) for
$\zeta(t+1)$ and (25) for $\eta(t+1)$.

Deviation: the paper prints the factor $2$ where this statement has $1/2$; as printed the
series sums to $4\lambda(t+1)$ (for $q = t = 1$: about $4.935$ against
$\lambda(2) = \pi^2/8 \approx 1.234$).

Source: Anthony Sofo and Junesang Choi, *New Series Representations for the Riemann Zeta
Function and Its Associated Functions*, INTEGERS 24 (2024), Article A45, Theorem 3,
equation (28) (`integers-2024-A45-thm-3`). -/
public theorem tendsto_strideSums_dirichletLambda (q t : ℕ) (hq : 0 < q)
    (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        (2 * ((n : ℝ) + 1) + q) / (2 * (((n : ℝ) + 1) * ((n : ℝ) + 1 + q))) *
          (strideAlternatingSum q t (n + 1) + (-1 : ℝ) ^ n * strideSignedSum q t (n + 1)))
      atTop (𝓝 (∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) ^ (t + 1))) := by
  have hs0 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (t + 1)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hs : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (t + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs0
  have hs_alt : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1) ^ (t + 1))) :=
    hs.of_norm_bounded fun n ↦ by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (by positivity)]
  have hzeta_re : (riemannZeta ((t : ℂ) + 1)).re = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (t + 1) := by
    have hsc0 : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ (t + 1)) := by
      simpa using Complex.summable_ofReal.mpr hs0
    have hz : riemannZeta ((t : ℂ) + 1) =
        ∑' n : ℕ, ((1 / ((n : ℝ) + 1) ^ (t + 1) : ℝ) : ℂ) := by
      rw [← Nat.cast_add_one, zeta_nat_eq_tsum_of_gt_one (by omega), hsc0.tsum_eq_zero_add]
      simp [zero_pow (by omega : t + 1 ≠ 0)]
    rw [hz, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have h1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      (2 * ((n : ℝ) + 1) + q) / (((n : ℝ) + 1) * ((n : ℝ) + 1 + q)) *
        strideAlternatingSum q t (n + 1))
      atTop (𝓝 (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (t + 1))) := by
    rw [← hzeta_re]
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp
        (tendsto_strideAlternatingSum_riemannZeta q t hq ht)
  have h2 := tendsto_strideSignedSum_dirichletEta q t hq ht
  have hsum := (h1.add h2).div_const 2
  have hlim : ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (t + 1)) +
        ∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ (t + 1)) / 2 =
      ∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) ^ (t + 1) := by
    have hcongr : (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ (t + 1)) =
        ∑' n : ℕ, (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1) ^ (t + 1)) :=
      tsum_congr fun n ↦ by ring
    rw [hcongr, tsum_add_neg_one_pow_div_two_real hs hs_alt]
    refine tsum_congr fun n ↦ ?_
    push_cast
    rfl
  rw [hlim] at hsum
  refine hsum.congr fun N ↦ ?_
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- **Higher-power stride series for the Dirichlet eta function.** Let $q, t \ge 1$ be integers,
let $p \ge 0$ be an even integer, and let $T_{q,t}(n)$ denote the signed stride sum. Then the
partial sums
$$\sum_{n=1}^{N} (-1)^{n+1} \frac{n^{p+1} + (n+q)^{p+1}}{(n(n+q))^{p+1}} T_{q,t}(n)$$
converge, as $N \to \infty$, to $\eta(p+t+1)$, where $\eta(s) = \sum_{n \ge 1} (-1)^{n+1} n^{-s}$
is the Dirichlet eta function.

Source: Anthony Sofo and Junesang Choi, *New Series Representations for the Riemann Zeta
Function and Its Associated Functions*, INTEGERS 24 (2024), Article A45, Theorem 5,
equation (40). -/
public theorem tendsto_strideSignedSum_dirichletEta_add (q t p : ℕ) (hq : 0 < q)
    (ht : 0 < t) (hp : Even p) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (((n : ℝ) + 1) ^ (p + 1) + ((n : ℝ) + 1 + q) ^ (p + 1)) /
          (((n : ℝ) + 1) * ((n : ℝ) + 1 + q)) ^ (p + 1) * strideSignedSum q t (n + 1))
      atTop (𝓝 (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ (p + t + 1))) := by
  let _ := hp
  let s (n : ℕ) := (-1 : ℝ) ^ n * strideSignedSum q t (n + 1)
  let f (n : ℕ) := s n / ((n : ℝ) + 1) ^ (p + 1)
  let g (n : ℕ) := (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ (p + t + 1)
  let w (n : ℕ) :=
    (-1 : ℝ) ^ n * (((n : ℝ) + 1) ^ (p + 1) + ((n : ℝ) + 1 + q) ^ (p + 1)) /
      (((n : ℝ) + 1) * ((n : ℝ) + 1 + q)) ^ (p + 1) * strideSignedSum q t (n + 1)
  have hsign : (-1 : ℝ) ^ q * (-1) ^ (q + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have hstep (n : ℕ) :
      s (n + q) = (-1 : ℝ) ^ (n + q) / (((n + q : ℕ) : ℝ) + 1) ^ t - s n := by
    have h := strideSignedSum_add (t := t) hq (Nat.succ_pos n)
    rw [Nat.add_right_comm n 1 q] at h
    dsimp only [s]
    rw [h, mul_add, pow_add (-1 : ℝ) n q,
      ← mul_assoc ((-1 : ℝ) ^ n * (-1) ^ q),
      mul_assoc ((-1 : ℝ) ^ n) ((-1) ^ q) ((-1) ^ (q + 1)), hsign]
    push_cast
    ring
  have hterm (n : ℕ) : w n + f (n + q) = f n + g (n + q) := by
    have hweight :
        (((n : ℝ) + 1) ^ (p + 1) + ((n : ℝ) + 1 + q) ^ (p + 1)) /
          (((n : ℝ) + 1) * ((n : ℝ) + 1 + q)) ^ (p + 1) =
            1 / ((n : ℝ) + 1) ^ (p + 1) + 1 / ((n : ℝ) + 1 + q) ^ (p + 1) := by
      rw [mul_pow, div_add_div _ _ (by positivity) (by positivity)]
      ring
    have hw : w n = (1 / ((n : ℝ) + 1) ^ (p + 1) + 1 / ((n : ℝ) + 1 + q) ^ (p + 1)) * s n := by
      dsimp only [w, s]
      rw [← hweight]
      ring
    rw [hw]
    dsimp only [f, g]
    rw [hstep, show (((n + q : ℕ) : ℝ) + 1) = (n : ℝ) + 1 + q by push_cast; ring,
      show p + t + 1 = t + (p + 1) by omega, pow_add _ t (p + 1)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hinit : ∑ n ∈ Finset.range q, f n = ∑ n ∈ Finset.range q, g n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    dsimp only [f, g, s]
    rw [strideSignedSum_of_le (Nat.succ_pos n) (Finset.mem_range.mp hn), Nat.cast_succ,
      show p + t + 1 = t + (p + 1) by omega, pow_add _ t (p + 1)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hfin (N : ℕ) :
      (∑ n ∈ Finset.range N, w n) =
        (∑ n ∈ Finset.range (N + q), g n) - ∑ j ∈ Finset.range q, f (N + j) := by
    have hfN := Finset.sum_range_add f N q
    have hfq := Finset.sum_range_add f q N
    have hgq := Finset.sum_range_add g q N
    rw [Nat.add_comm q N] at hfq hgq
    have h := Finset.sum_congr (s₁ := Finset.range N) rfl (fun n _ ↦ hterm n)
    simp only [Finset.sum_add_distrib, Nat.add_comm _ q] at h
    linarith
  have hf : Tendsto f atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ ↦ (1 + Real.log x) / x) atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa only [pow_one, one_mul, add_zero] using
          Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa only [add_div, id_eq, zero_add] using
        (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id).const_div_atTop 1 |>.add h
    apply squeeze_zero_norm (a := fun n : ℕ ↦ (1 + Real.log ((n : ℝ) + 1)) / ((n : ℝ) + 1))
    · intro n
      dsimp only [f, s]
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (show 0 ≤ ((n : ℝ) + 1) ^ (p + 1) by positivity)]
      have hpow : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ (p + 1) := by
        simpa only [pow_one] using
          pow_le_pow_right₀ (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n])
            (show 1 ≤ p + 1 by omega)
      calc
        ‖strideSignedSum q t (n + 1)‖ / ((n : ℝ) + 1) ^ (p + 1)
            ≤ ‖strideSignedSum q t (n + 1)‖ / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hpow
        _ ≤ (1 + Real.log ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          refine (norm_strideSignedSum_le_harmonic_local hq ht n).trans ?_
          simpa only [Nat.cast_add, Nat.cast_one] using harmonic_le_one_add_log (n + 1)
    · simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        hlog.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hboundary : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range q, f (N + j)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range q) (fun j _ ↦ hf.comp (tendsto_add_atTop_nat j))
  have hgAbs : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (p + t + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < p + t + 1 by omega))
  have hg : Summable g := hgAbs.of_norm_bounded fun n ↦ by
    dsimp only [g]
    rw [norm_div, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
      Real.norm_of_nonneg (by positivity)]
  have hlim := (hg.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat q)).sub hboundary
  simp only [sub_zero] at hlim
  exact hlim.congr fun N ↦ (hfin N).symm

end

end MetaMathlibExt
