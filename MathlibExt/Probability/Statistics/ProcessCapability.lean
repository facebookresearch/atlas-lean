/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Process capability indices

`cp` and `cpk` are scalar formulas for the population indices. Their statistical
interpretation uses a positive standard deviation and ordered specification limits.
The mean need not lie between the limits. Reversed limits admit no passing value.
No distribution or sample estimator is specified here.

The population formulas are from the NIST/SEMATECH e-Handbook of Statistical
Methods, §6.1.6 (<https://www.itl.nist.gov/div898/handbook/pmc/section1/pmc16.htm>).
-/

public section

namespace ProbabilityTheory.ProcessCapability

/-- The population index $C_p$: the specification width `usl - lsl` divided by six
population standard deviations `σ`. -/
@[expose] noncomputable def cp (lsl usl σ : ℝ) : ℝ :=
  (usl - lsl) / (6 * σ)

/-- The population index $C_{pk}$: the smaller of the two signed distances from the
population mean `μ` to the specification limits, divided by `3 * σ`. In particular,
it can be negative if the mean lies outside the limits. -/
@[expose] noncomputable def cpk (lsl usl μ σ : ℝ) : ℝ :=
  min ((usl - μ) / (3 * σ)) ((μ - lsl) / (3 * σ))

/-- $C_{pk}$ is $C_p$ minus the absolute deviation from the specification midpoint
in units of three population standard deviations. -/
lemma cpk_eq_cp_sub_abs {lsl usl μ σ : ℝ} (_hlim : lsl ≤ usl) (hσ : 0 < σ) :
    cpk lsl usl μ σ = cp lsl usl σ - |μ - (lsl + usl) / 2| / (3 * σ) := by
  have hden : 0 < 3 * σ := mul_pos (by norm_num) hσ
  rcases le_total μ ((lsl + usl) / 2) with hμ | hμ
  · have hmin : (μ - lsl) / (3 * σ) ≤ (usl - μ) / (3 * σ) :=
      (div_le_div_iff_of_pos_right hden).2 (by linarith only [hμ])
    rw [cpk, min_eq_right hmin, cp, abs_of_nonpos (sub_nonpos.mpr hμ)]
    field_simp [ne_of_gt hσ]
    ring
  · have hmin : (usl - μ) / (3 * σ) ≤ (μ - lsl) / (3 * σ) :=
      (div_le_div_iff_of_pos_right hden).2 (by linarith only [hμ])
    rw [cpk, min_eq_left hmin, cp, abs_of_nonneg (sub_nonneg.mpr hμ)]
    field_simp [ne_of_gt hσ]
    ring

/-- $C_{pk}$ is at most $C_p$ for ordered limits and positive standard deviation. -/
lemma cpk_le_cp {lsl usl μ σ : ℝ} (hlim : lsl ≤ usl) (hσ : 0 < σ) :
    cpk lsl usl μ σ ≤ cp lsl usl σ := by
  have hden : 0 < 3 * σ := mul_pos (by norm_num) hσ
  rw [cpk_eq_cp_sub_abs hlim hσ]
  exact sub_le_self _ (div_nonneg (abs_nonneg _) hden.le)

/-- The indices agree exactly when the population mean is the specification midpoint. -/
lemma cpk_eq_cp_iff {lsl usl μ σ : ℝ} (hlim : lsl ≤ usl) (hσ : 0 < σ) :
    cpk lsl usl μ σ = cp lsl usl σ ↔ μ = (lsl + usl) / 2 := by
  have hden : 3 * σ ≠ 0 := ne_of_gt (mul_pos (by norm_num) hσ)
  rw [cpk_eq_cp_sub_abs hlim hσ]
  constructor
  · intro h
    have hdiv : |μ - (lsl + usl) / 2| / (3 * σ) = 0 := by linarith only [h]
    exact sub_eq_zero.mp (abs_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hden))
  · intro h
    rw [sub_eq_zero.mpr h, abs_zero, zero_div, sub_zero]

/-- Zero-width specifications give $C_p = 0$. -/
@[simp] lemma cp_same (l σ : ℝ) : cp l l σ = 0 := by
  simp [cp]

/-- When the limits coincide, $C_{pk}$ is the negative of the scaled absolute
distance from the population mean to their common value. -/
lemma cpk_same (l μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    cpk l l μ σ = -(|μ - l| / (3 * σ)) := by
  have hmid : (l + l) / 2 = l := by ring
  rw [cpk_eq_cp_sub_abs (le_refl l) hσ, cp_same, hmid, zero_sub]

/-- Zero-width specifications give a nonpositive $C_{pk}$. -/
lemma cpk_same_nonpos (l μ : ℝ) {σ : ℝ} (hσ : 0 < σ) : cpk l l μ σ ≤ 0 := by
  simpa only [cp_same] using cpk_le_cp (μ := μ) (le_refl l) hσ

/-- A positive affine change of units preserves the pass event pointwise, including
values exactly at either specification limit. -/
lemma pass_iff_affine_pos {lsl usl x b : ℝ} (a : ℝ) (hb : 0 < b) :
    (lsl ≤ x ∧ x ≤ usl) ↔
      (a + b * lsl ≤ a + b * x ∧ a + b * x ≤ a + b * usl) := by
  simp only [add_le_add_iff_left, mul_le_mul_iff_right₀ hb]

/-- A negative affine scale swaps the limits: the transformed upper specification
limit becomes the lower bound, and the transformed lower limit becomes the upper bound. -/
lemma pass_iff_affine_neg {lsl usl x b : ℝ} (a : ℝ) (hb : b < 0) :
    (lsl ≤ x ∧ x ≤ usl) ↔
      (a + b * usl ≤ a + b * x ∧ a + b * x ≤ a + b * lsl) := by
  have hreverse (u v : ℝ) : a + b * u ≤ a + b * v ↔ v ≤ u := by
    have hneg : 0 < -b := neg_pos.mpr hb
    have h : (-b) * v ≤ (-b) * u ↔ v ≤ u := mul_le_mul_iff_right₀ hneg
    simpa only [add_le_add_iff_left, neg_mul, neg_le_neg_iff] using h
  rw [hreverse usl x, hreverse x lsl]
  exact and_comm

private lemma affine_gap_div {a b u v k σ : ℝ} (hb : b ≠ 0) (hσ : σ ≠ 0) (hk : k ≠ 0) :
    (a + b * u - (a + b * v)) / (k * (b * σ)) = (u - v) / (k * σ) := by
  field_simp [hb, hσ, hk]
  ring

/-- A positive affine change of units leaves $C_p$ unchanged when the population
standard deviation scales by the same positive factor as the specification width. -/
lemma cp_affine_pos {lsl usl σ b : ℝ} (a : ℝ) (hb : 0 < b) (_hlim : lsl ≤ usl)
    (hσ : 0 < σ) : cp (a + b * lsl) (a + b * usl) (b * σ) = cp lsl usl σ := by
  unfold cp
  exact affine_gap_div (ne_of_gt hb) (ne_of_gt hσ) (by norm_num)

/-- A positive affine change of units leaves $C_{pk}$ unchanged when applied to both
limits and the population mean, with the standard deviation scaled by the positive factor. -/
lemma cpk_affine_pos {lsl usl μ σ b : ℝ} (a : ℝ) (hb : 0 < b) (_hlim : lsl ≤ usl)
    (hσ : 0 < σ) : cpk (a + b * lsl) (a + b * usl) (a + b * μ) (b * σ) = cpk lsl usl μ σ := by
  have hscale (u v : ℝ) :
      (a + b * u - (a + b * v)) / (3 * (b * σ)) = (u - v) / (3 * σ) :=
    affine_gap_div (ne_of_gt hb) (ne_of_gt hσ) (by norm_num)
  simp only [cpk, hscale]

end ProbabilityTheory.ProcessCapability
