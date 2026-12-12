/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The Duffin–Schaeffer set: upper bound for the Hausdorff dimension

This file proves the upper bound $\dim_{\mathcal{H}} \mathcal{A}(\psi) \le \min(s(\psi), 1)$ in
Corollary 3 of D. Koukoulopoulos and J. Maynard (*On the Duffin–Schaeffer conjecture*, Ann. of
Math. 192 (2020), 251–307), by the natural covers of $\mathcal{A}(\psi)$. It also records the
basic properties of the convergence exponent $s(\psi)$ used for the lower bound.

## Main statements

* `dimH_𝒜_le`: $\dim_{\mathcal{H}} \mathcal{A}(\psi) \le \min(s(\psi), 1)$.
* `summable_of_s_inf_lt`, `not_summable_of_lt_s_inf`: the series defining $s(\psi)$ converges
  above $s(\psi)$ and diverges below it.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture

open NNReal ENNReal MeasureTheory Filter Set Metric
open scoped Nat Topology

variable {ψ : ℕ+ → ℝ≥0}

private lemma ratio_le_one (hψ : ∀ n, ψ n ∈ Set.Icc 0 (1 / 2)) (q : ℕ+) : ψ q / q ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  have h1 : ψ q ≤ 1 := (hψ q).2.trans (by norm_num)
  exact h1.trans (by exact_mod_cast q.pos)

private lemma rpow_anti {x : ℝ≥0} (hx : x ≤ 1) {y z : ℝ} (hz : 0 ≤ z) (hyz : z ≤ y) :
    x ^ y ≤ x ^ z := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x) with h | h
  · subst x
    rcases eq_or_lt_of_le (hz.trans hyz) with hy | hy
    · rw [← hy, le_antisymm (hy ▸ hyz) hz]
    · rw [NNReal.zero_rpow hy.ne']; positivity
  · exact NNReal.rpow_le_rpow_of_exponent_ge h hx hyz

private lemma summable_three (hψ : ∀ n, ψ n ∈ Set.Icc 0 (1 / 2)) :
    Summable fun q : ℕ+ ↦ (φ q : ℝ≥0) * (ψ q / q) ^ ((3 : ℝ≥0) : ℝ) := by
  have h2 : Summable fun n : ℕ ↦ ((n : ℝ≥0) ^ (2 : ℝ))⁻¹ :=
    NNReal.summable_rpow_inv.mpr (by norm_num)
  refine NNReal.summable_of_le (fun q ↦ ?_) (NNReal.summable_comp_injective h2 PNat.coe_injective)
  have hq : (0 : ℝ≥0) < q := by exact_mod_cast q.pos
  have hψq : ψ q / q ≤ (q : ℝ≥0)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) ((hψ q).2.trans (by norm_num))
  have hφ : (φ q : ℝ≥0) ≤ q := by exact_mod_cast Nat.totient_le q
  simp only [Function.comp, NNReal.coe_ofNat]
  calc (φ q : ℝ≥0) * (ψ q / q) ^ (3 : ℝ) ≤ q * ((q : ℝ≥0)⁻¹) ^ (3 : ℝ) := by
        gcongr
    _ = ((q : ℝ≥0) ^ (2 : ℝ))⁻¹ := by
        rw [NNReal.inv_rpow, ← NNReal.rpow_neg, ← NNReal.rpow_neg,
          show (-2 : ℝ) = 1 + -3 by norm_num, NNReal.rpow_add hq.ne', NNReal.rpow_one]

private lemma summable_mono (hψ : ∀ n, ψ n ∈ Set.Icc 0 (1 / 2)) {b c : ℝ≥0} (hbc : b ≤ c)
    (hb : Summable fun q : ℕ+ ↦ (φ q : ℝ≥0) * (ψ q / q) ^ b.1) :
    Summable fun q : ℕ+ ↦ (φ q : ℝ≥0) * (ψ q / q) ^ c.1 :=
  NNReal.summable_of_le
    (fun q ↦ mul_le_mul_of_nonneg_left (rpow_anti (ratio_le_one hψ q) b.2 hbc) (by positivity)) hb

/-- **Summability above the convergence exponent.** If $\psi$ takes values in $[0, 1/2]$ and
$\beta > s(\psi)$, then $\sum_{q \ge 1} \varphi(q) (\psi(q)/q)^{\beta}$ converges. The set of
exponents of convergence is nonempty (it contains $3$) and upward closed, since
$\psi(q)/q \le 1$. -/
theorem summable_of_s_inf_lt (hψ : ∀ n, ψ n ∈ Set.Icc 0 (1 / 2)) {β : ℝ≥0} (h : s_inf ψ < β) :
    Summable fun q : ℕ+ ↦ (φ q : ℝ≥0) * (ψ q / q) ^ β.1 := by
  obtain ⟨b, hb, hbβ⟩ := exists_lt_of_csInf_lt ⟨3, summable_three hψ⟩ h
  exact summable_mono hψ hbβ.le hb

/-- **Divergence below the convergence exponent.** If $\beta < s(\psi)$, then
$\sum_{q \ge 1} \varphi(q) (\psi(q)/q)^{\beta}$ diverges, by the definition of $s(\psi)$ as an
infimum. -/
theorem not_summable_of_lt_s_inf {β : ℝ≥0} (h : β < s_inf ψ) :
    ¬ Summable fun q : ℕ+ ↦ (φ q : ℝ≥0) * (ψ q / q) ^ β.1 :=
  fun hs ↦ (csInf_le (OrderBot.bddBelow _) hs).not_gt h

/-- **Size of the numerator of an approximation.** If $\alpha \le 1$ and
$|\alpha - a/q| \le t$ for a natural number $a$ and a positive integer $q$, then
$a \le q(1 + t)$. -/
theorem natCast_le_mul_of_abs_sub_le {α : ℝ} (hα : α ≤ 1) {a : ℕ} {q : ℕ+} {t : ℝ}
    (h : |α - a / q| ≤ t) :
    (a : ℝ) ≤ q * (1 + t) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast q.pos
  rw [← div_le_iff₀' hq]
  linarith [(abs_le.mp h).1]

private lemma le_of_inequality (hψ : ∀ n, ψ n ∈ Set.Icc 0 (1 / 2)) {α : ℝ} (hα : α ≤ 1) {a : ℕ}
    {q : ℕ+} (h : inequality_1_7 ψ α a q) : a ≤ q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast q.pos
  have h1 := natCast_le_mul_of_abs_sub_le hα h
  rw [mul_add, mul_one, mul_div_cancel₀ _ hq.ne'] at h1
  have h2 : (ψ q : ℝ) ≤ 1 / 2 := by exact_mod_cast (hψ q).2
  have h3 : (a : ℝ) < (q : ℕ) + 1 := by linarith
  exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h3)

private lemma card_filter_le (q : ℕ) (hq : 0 < q) :
    ((Finset.range (q + 1)).filter (fun a ↦ Nat.Coprime a q ∧ a ≤ q)).card ≤ 2 * φ q := by
  have h1 : ((Finset.range q).filter (fun a ↦ Nat.Coprime a q ∧ a ≤ q)).card = φ q := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
    constructor
    · rintro ⟨h, hc, -⟩; exact ⟨h, hc⟩
    · rintro ⟨h, hc⟩; exact ⟨h, hc, h.le⟩
  have h2 := Nat.totient_pos.mpr hq
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · exact (Finset.card_insert_le _ _).trans (by omega)
  · omega

/-- The interval $[a/q - \psi(q)/q, a/q + \psi(q)/q]$ for $p = (q, a)$ with $\gcd(a, q) = 1$,
$a \le q$ and $N \le q$; empty otherwise. -/
private noncomputable def coverSet (ψ : ℕ+ → ℝ≥0) (N : ℕ) (p : ℕ+ × ℕ) : Set ℝ :=
  if Nat.Coprime p.2 p.1 ∧ p.2 ≤ p.1 ∧ N ≤ (p.1 : ℕ) then
    Icc ((p.2 : ℝ) / p.1 - ψ p.1 / p.1) (p.2 / p.1 + ψ p.1 / p.1)
  else ∅

private lemma ediam_coverSet_rpow_le {β : ℝ≥0} (hβ : 0 < β) (N : ℕ) (p : ℕ+ × ℕ) :
    ediam (coverSet ψ N p) ^ (β : ℝ) ≤
      if Nat.Coprime p.2 p.1 ∧ p.2 ≤ p.1 ∧ N ≤ (p.1 : ℕ) then
        2 ^ (β : ℝ) * (((ψ p.1 / p.1) ^ (β : ℝ) : ℝ≥0) : ℝ≥0∞)
      else 0 := by
  unfold coverSet
  split_ifs with h
  · rw [Real.ediam_Icc, ENNReal.coe_rpow_of_nonneg _ β.coe_nonneg,
      ← ENNReal.mul_rpow_of_nonneg _ _ β.coe_nonneg]
    gcongr
    rw [show (p.2 : ℝ) / p.1 + ψ p.1 / p.1 - (p.2 / p.1 - ψ p.1 / p.1) =
      2 * ((ψ p.1 / p.1 : ℝ≥0) : ℝ) by push_cast; ring]
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]
    simp
  · simp [ENNReal.zero_rpow_of_pos (NNReal.coe_pos.mpr hβ)]

private lemma tsum_coverSet_le {β : ℝ≥0} (hβ : 0 < β) (N : ℕ) :
    ∑' p, ediam (coverSet ψ N p) ^ (β : ℝ) ≤
      2 * 2 ^ (β : ℝ) * ∑' q : ℕ+, if N ≤ (q : ℕ) then
        (((φ q : ℝ≥0) * (ψ q / q) ^ (β : ℝ) : ℝ≥0) : ℝ≥0∞) else 0 := by
  refine (tsum_le_tsum (ediam_coverSet_rpow_le hβ N)).trans ?_
  rw [tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun q ↦ ?_
  set c : ℝ≥0∞ := 2 ^ (β : ℝ) * (((ψ q / q) ^ (β : ℝ) : ℝ≥0) : ℝ≥0∞)
  rw [tsum_eq_sum (s := Finset.range (q + 1)) (fun a ha ↦ by
    simp only [Finset.mem_range, not_lt] at ha
    simp only [ite_eq_right_iff]
    exact fun h ↦ absurd h.2.1 (by omega))]
  split_ifs with hN
  · simp only [hN, and_true]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard := card_filter_le (q : ℕ) q.pos
    calc (((Finset.range (q + 1)).filter (fun a ↦ Nat.Coprime a q ∧ a ≤ q)).card : ℝ≥0∞) * c
        ≤ ((2 * φ q : ℕ) : ℝ≥0∞) * c := by gcongr
      _ = _ := by simp only [c]; push_cast; ring
  · simp [hN]

private lemma tendsto_tsum_tail (g : ℕ+ → ℝ≥0∞) (hg : ∑' q, g q ≠ ∞) :
    Tendsto (fun N : ℕ ↦ ∑' q : ℕ+, if N ≤ (q : ℕ) then g q else 0) atTop (𝓝 0) := by
  let s : ℕ → Finset ℕ+ := fun N ↦
    (Finset.range N).preimage PNat.val PNat.coe_injective.injOn
  have hs : Tendsto s atTop atTop := by
    refine Filter.tendsto_atTop_finset_of_monotone (fun M N h q hq ↦ ?_) (fun q ↦ ⟨q + 1, ?_⟩)
    · simp only [s, Finset.mem_preimage, Finset.mem_range] at hq ⊢; omega
    · simp [s]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((ENNReal.tendsto_tsum_compl_atTop_zero hg).comp hs) (fun N ↦ zero_le) (fun N ↦ ?_)
  change _ ≤ ∑' b : ((s N : Set ℕ+)ᶜ : Set ℕ+), g b
  rw [tsum_subtype ((s N : Set ℕ+)ᶜ) g]
  refine tsum_le_tsum fun q ↦ ?_
  split_ifs with h
  · rw [Set.indicator_of_mem]
    simp [s, h]
  · exact zero_le

private lemma subset_iUnion_coverSet (hψ : ∀ n, ψ n ∈ Set.Icc 0 (1 / 2)) (N : ℕ) :
    𝒜 ψ ⊆ ⋃ p, coverSet ψ N p := by
  rintro α ⟨hα, hinf⟩
  have hfin : (Iic N ×ˢ (PNat.val ⁻¹' Iio N) : Set (ℕ × ℕ+)).Finite :=
    (finite_Iic N).prod ((finite_Iio N).preimage PNat.coe_injective.injOn)
  obtain ⟨⟨a, q⟩, ⟨hcop, hineq⟩, hnot⟩ := (hinf.sdiff hfin).nonempty
  have haq := le_of_inequality hψ hα.2 hineq
  have hNq : N ≤ (q : ℕ) := by
    by_contra h
    exact hnot ⟨show a ≤ N by omega, show (q : ℕ) < N by omega⟩
  refine mem_iUnion.2 ⟨(q, a), ?_⟩
  rw [coverSet, ite_eq_left (⟨hcop, haq, hNq⟩ : Nat.Coprime a q ∧ a ≤ q ∧ N ≤ (q : ℕ))]
  have := abs_le.mp hineq
  constructor <;> linarith [this.1, this.2]

private lemma ediam_coverSet_le (hψ : ∀ n, ψ n ∈ Set.Icc 0 (1 / 2)) {N : ℕ} (hN : 1 ≤ N)
    (p : ℕ+ × ℕ) : ediam (coverSet ψ N p) ≤ ENNReal.ofReal (1 / N) := by
  unfold coverSet
  split_ifs with h
  · rw [Real.ediam_Icc]
    apply ENNReal.ofReal_le_ofReal
    have hq : (0 : ℝ) < p.1 := by exact_mod_cast p.1.pos
    have hψq : (ψ p.1 : ℝ) ≤ 1 / 2 := by exact_mod_cast (hψ p.1).2
    have hN' : (N : ℝ) ≤ p.1 := by exact_mod_cast h.2.2
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    calc (p.2 : ℝ) / p.1 + ψ p.1 / p.1 - (p.2 / p.1 - ψ p.1 / p.1) = 2 * ψ p.1 / p.1 := by
          ring
      _ ≤ 1 / p.1 := by gcongr; linarith
      _ ≤ 1 / N := one_div_le_one_div_of_le hN0 hN'
  · simp

private lemma hausdorffMeasure_𝒜_eq_zero (hψ : ∀ n, ψ n ∈ Set.Icc 0 (1 / 2)) {β : ℝ≥0}
    (hβ : 0 < β) (hs : Summable fun q : ℕ+ ↦ (φ q : ℝ≥0) * (ψ q / q) ^ β.1) :
    μH[β] (𝒜 ψ) = 0 := by
  have hr : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (1 / N)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hle := Measure.hausdorffMeasure_le_liminf_tsum (β : ℝ) (𝒜 ψ) _ hr (coverSet ψ)
    ((eventually_ge_atTop 1).mono fun N hN ↦ ediam_coverSet_le hψ hN)
    (Eventually.of_forall (subset_iUnion_coverSet hψ))
  have hg : ∑' q : ℕ+, (((φ q : ℝ≥0) * (ψ q / q) ^ (β : ℝ) : ℝ≥0) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.tsum_coe_ne_top_iff_summable.mpr hs
  have hT := ENNReal.Tendsto.const_mul (tendsto_tsum_tail _ hg)
    (Or.inr (by finiteness : (2 * 2 ^ (β : ℝ) : ℝ≥0∞) ≠ ∞))
  rw [mul_zero] at hT
  refine le_antisymm (hle.trans ?_) (zero_le)
  exact (liminf_le_liminf (Eventually.of_forall (tsum_coverSet_le hβ))).trans hT.liminf_eq.le

private lemma dimH_𝒜_le_of_summable (hψ : ∀ n, ψ n ∈ Set.Icc 0 (1 / 2)) {β : ℝ≥0} (hβ : 0 < β)
    (hs : Summable fun q : ℕ+ ↦ (φ q : ℝ≥0) * (ψ q / q) ^ β.1) : dimH (𝒜 ψ) ≤ β :=
  dimH_le_of_hausdorffMeasure_ne_top (by
    rw [hausdorffMeasure_𝒜_eq_zero hψ hβ hs]; exact ENNReal.zero_ne_top)

/-- **Upper bound in Koukoulopoulos–Maynard Corollary 3.** For every function $\psi$ from the
positive integers to $[0, 1/2]$, $\dim_{\mathcal{H}} \mathcal{A}(\psi) \le \min(s(\psi), 1)$.
For $\beta > s(\psi)$ the intervals $[a/q - \psi(q)/q, a/q + \psi(q)/q]$ with $q \ge N$,
$a \le q$ and $\gcd(a, q) = 1$ cover $\mathcal{A}(\psi)$, and their $\beta$-dimensional
content is at most $2^{1 + \beta} \sum_{q \ge N} \varphi(q) (\psi(q)/q)^{\beta} \to 0$
(D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Corollary 3). -/
theorem dimH_𝒜_le (ψ : ℕ+ → ℝ≥0) (hψ : ∀ n, ψ n ∈ Set.Icc 0 (1 / 2)) :
    dimH (𝒜 ψ) ≤ min (s_inf ψ) 1 := by
  rw [ENNReal.coe_min, ENNReal.coe_one]
  refine le_min (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_) ?_
  · induction c using ENNReal.recTopCoe with
    | top => exact le_top
    | coe b =>
      have hb : s_inf ψ < b := ENNReal.coe_lt_coe.mp hc
      exact dimH_𝒜_le_of_summable hψ ((zero_le).trans_lt hb) (summable_of_s_inf_lt hψ hb)
  · simpa [Real.dimH_univ] using dimH_mono (subset_univ (𝒜 ψ))

end MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture
