/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Assembly

@[expose] public section

/-! # Total endpoint mass is at most `1` under feasibility

For finitely many independent buyers with continuous concave curves `r_j` and `r_j(0) ≥ 0`, the
anonymous revenue at price `p` tends to the total endpoint mass as `p → ∞`
(`tendsto_apCurve_atTop`):

`p · (1 - ∏_j (1 - s_j(p))) → Σ_j r_j(0)`.

Proof outline:
* Each buyer has `p · s_j(p) → r_j(0)`, from `tendsto_mul_valueLaw_real_Ici`, and hence
  `s_j(p) → 0`.
* With `T = Σ_j s_j`, the union bound and the second-order Bonferroni bound `one_sub_prod_ge`
  give `T - T² ≤ 1 - ∏ (1 - s_j) ≤ T`.
* Both `p T` and `p T - (p T) T` tend to `Σ_j r_j(0)`.

No moment assumption is used.

Consequences:
* `sum_zero_le_one_of_feasible`: feasibility above `1` gives `Σ_j r_j(0) ≤ 1`.
* `maximizer_mass_le_one`, `maximizer_mass_lt_or_eq`: at the capped lex-maximizer the total
  endpoint mass is `< 1` or `= 1`. A mass `> 1` cannot occur.

The tests are in
`MathlibExtTest/GameTheory/MechanismDesign/SharpAnonymousPricing/MassBound.lean`. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.JQCompact (IsLexMax)

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- For `x : Fin N → ℝ` with `x i ∈ [0, 1]` for all `i`, `(∑ i, x i) - (∑ i, x i) ^ 2 ≤ 1 - ∏ i,
(1 - x i)`. -/
theorem one_sub_prod_ge : ∀ {N : ℕ} (x : Fin N → ℝ), (∀ i, x i ∈ Icc (0 : ℝ) 1) →
    (∑ i, x i) - (∑ i, x i) ^ 2 ≤ 1 - ∏ i, (1 - x i)
  | 0, _, _ => by simp
  | N + 1, x, hx => by
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have hS : (∑ i : Fin N, x i.succ) - (∑ i : Fin N, x i.succ) ^ 2 ≤
        1 - ∏ i : Fin N, (1 - x i.succ) :=
      one_sub_prod_ge (fun i => x i.succ) (fun i => hx i.succ)
    have hU : 1 - ∏ i : Fin N, (1 - x i.succ) ≤ ∑ i : Fin N, x i.succ :=
      one_sub_prod_le_sum (fun i => x i.succ) (fun i => hx i.succ)
    have hS0 : 0 ≤ ∑ i : Fin N, x i.succ := Finset.sum_nonneg fun i _ => (hx i.succ).1
    have hx0 := hx 0
    have hP : 0 ≤ x 0 * ((∏ i : Fin N, (1 - x i.succ)) - (1 - ∑ i : Fin N, x i.succ)) :=
      mul_nonneg hx0.1 (by linarith)
    nlinarith [mul_nonneg hx0.1 hS0, mul_nonneg hx0.1 hx0.1]

variable {r : ℝ → ℝ}

/-- For `r` concave and continuous on `[0, 1]` with `0 ≤ r 0`, `p ↦ p * sellQuantile r p` tends
to `r 0` as `p → +∞`. -/
theorem tendsto_mul_sellQuantile (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) : Tendsto (fun p => p * sellQuantile r p) atTop (𝓝 (r 0)) :=
  (tendsto_mul_valueLaw_real_Ici hr hc h0).congr fun p => by rw [valueLaw_real_Ici hr hc h0 p]

/-- For `r` concave and continuous on `[0, 1]` with `0 ≤ r 0`, `sellQuantile r p` tends to `0`
as `p → +∞`. -/
theorem tendsto_sellQuantile_zero (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0) :
    Tendsto (sellQuantile r) atTop (𝓝 0) := by
  have h := (tendsto_mul_sellQuantile hr hc h0).div_atTop tendsto_id
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  change p * sellQuantile r p / p = sellQuantile r p
  rw [mul_comm, mul_div_assoc, div_self hp.ne', mul_one]

/-- **High-price limit of curve-level anonymous revenue.** For `N` curves `rr j` concave and
continuous on `[0, 1]` with `0 ≤ rr j 0`, `apCurve rr p` tends to `∑ j, rr j 0` as `p → +∞`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, Lemma 10. -/
theorem tendsto_apCurve_atTop {N : ℕ} {rr : Fin N → ℝ → ℝ}
    (hr : ∀ j, ConcaveOn ℝ (Icc 0 1) (rr j)) (hc : ∀ j, ContinuousOn (rr j) (Icc 0 1))
    (h0 : ∀ j, 0 ≤ rr j 0) : Tendsto (apCurve rr) atTop (𝓝 (∑ j, rr j 0)) := by
  have hpT : Tendsto (fun p => p * ∑ j, sellQuantile (rr j) p) atTop (𝓝 (∑ j, rr j 0)) := by
    have h : Tendsto (fun p => ∑ j, p * sellQuantile (rr j) p) atTop (𝓝 (∑ j, rr j 0)) :=
      tendsto_finsetSum _ fun j _ => tendsto_mul_sellQuantile (hr j) (hc j) (h0 j)
    exact h.congr fun p => (Finset.mul_sum _ _ _).symm
  have hT : Tendsto (fun p => ∑ j, sellQuantile (rr j) p) atTop (𝓝 0) := by
    have h : Tendsto (fun p => ∑ j, sellQuantile (rr j) p) atTop (𝓝 (∑ _j : Fin N, (0 : ℝ))) :=
      tendsto_finsetSum _ fun j _ => tendsto_sellQuantile_zero (hr j) (hc j) (h0 j)
    rwa [Finset.sum_const_zero] at h
  have hlow : Tendsto (fun p => p * (∑ j, sellQuantile (rr j) p) -
      p * (∑ j, sellQuantile (rr j) p) * ∑ j, sellQuantile (rr j) p) atTop
      (𝓝 (∑ j, rr j 0)) := by
    have h := hpT.sub (hpT.mul hT)
    rwa [mul_zero, sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hpT ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with p hp
    have hx : ∀ j, sellQuantile (rr j) p ∈ Icc (0 : ℝ) 1 := fun j =>
      (sellQuantile_mem (hc j) (h0 j) p).1
    have hb := one_sub_prod_ge (fun j => sellQuantile (rr j) p) hx
    have e : p * (∑ j, sellQuantile (rr j) p) -
        p * (∑ j, sellQuantile (rr j) p) * ∑ j, sellQuantile (rr j) p =
        p * ((∑ j, sellQuantile (rr j) p) - (∑ j, sellQuantile (rr j) p) ^ 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hb hp
  · filter_upwards [eventually_ge_atTop 0] with p hp
    exact mul_le_mul_of_nonneg_left
      (one_sub_prod_le_sum _ fun j => (sellQuantile_mem (hc j) (h0 j) p).1) hp

/-- For `N` curves `rr j` concave and continuous on `[0, 1]` with `0 ≤ rr j 0` and `apCurve rr p
≤ 1` for all `p > 1`, `∑ j, rr j 0 ≤ 1`. -/
theorem sum_zero_le_one_of_feasible {N : ℕ} {rr : Fin N → ℝ → ℝ}
    (hr : ∀ j, ConcaveOn ℝ (Icc 0 1) (rr j)) (hc : ∀ j, ContinuousOn (rr j) (Icc 0 1))
    (h0 : ∀ j, 0 ≤ rr j 0) (hfeas : ∀ p > 1, apCurve rr p ≤ 1) : ∑ j, rr j 0 ≤ 1 :=
  le_of_tendsto (tendsto_apCurve_atTop hr hc h0)
    (by filter_upwards [eventually_gt_atTop 1] with p hp; exact hfeas p hp)

variable {n : ℕ} {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ} {r₀ : ℝ}

/-- Given `Lemma2Shape (r i) (a i)`, `r₀ ≥ 0`, and `IsLexMax r a r₀ x`, `∑ j, famCurves r a r₀ x
j 0 ≤ 1`. -/
theorem maximizer_mass_le_one (h2 : ∀ i, Lemma2Shape (r i) (a i)) (hr₀ : 0 ≤ r₀)
    {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x) : ∑ j, famCurves r a r₀ x j 0 ≤ 1 := by
  have hbox := inBox_of_mem hmax.1
  have hcv : ∀ j, ConcaveOn ℝ (Icc 0 1) (famCurves r a r₀ x j) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [famCurves, Fin.cons_zero]; exact equalRevenue_concave _
    · simp only [famCurves, Fin.cons_succ]; exact (shape_of_inBox h2 hbox i).concave
  exact sum_zero_le_one_of_feasible hcv (famCurves_cont h2 hmax)
    (famCurves_zero_nonneg h2 hr₀ hmax) ((chopFeasible_iff h2 hr₀ hbox).mp hmax.1.1.2)

/-- Given `Lemma2Shape (r i) (a i)`, `r₀ ≥ 0`, and `IsLexMax r a r₀ x`, either `∑ j, famCurves r
a r₀ x j 0 < 1` or `∑ j, famCurves r a r₀ x j 0 = 1`. -/
theorem maximizer_mass_lt_or_eq (h2 : ∀ i, Lemma2Shape (r i) (a i)) (hr₀ : 0 ≤ r₀)
    {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x) :
    ∑ j, famCurves r a r₀ x j 0 < 1 ∨ ∑ j, famCurves r a r₀ x j 0 = 1 :=
  lt_or_eq_of_le (maximizer_mass_le_one h2 hr₀ hmax)

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
