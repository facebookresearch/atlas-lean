/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.GevDensity

/-! # The one-parameter family of weighted sums

For `0 < q < 1`, the density of `q X₁ + (1 - q) X₂` with `X₁` exponential and `X₂` GEV is
`x ↦ ∫ s, w s * H q x s`, `H q x s = g ((x - q s)/(1 - q)) / (1 - q)`, `w` the exponential
density. -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.GevCore

variable {lam r ξ σ μ : ℝ}

theorem exponentialPDFReal_eq (r x : ℝ) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

theorem exponentialPDFReal_nonneg' (hr : 0 ≤ r) (x : ℝ) : 0 ≤ exponentialPDFReal r x := by
  rw [exponentialPDFReal_eq]; split_ifs <;> positivity

theorem integrable_exponentialPDFReal (hr : 0 < r) : Integrable (exponentialPDFReal r) := by
  have h := lintegral_exponentialPDF_eq_one hr
  refine ⟨(measurable_exponentialPDFReal r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (exponentialPDFReal_nonneg' hr.le))]
  simp only [exponentialPDF] at h
  rw [h]; exact ENNReal.one_lt_top

theorem integrable_mul_exponentialPDFReal (hr : 0 < r) :
    Integrable (fun s => s * exponentialPDFReal r s) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-r * x ^ (1 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos hr
  have h2 : IntegrableOn (fun x : ℝ => x * (r * Real.exp (-(r * x)))) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (h1.const_mul r) (fun x _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]; ring_nf
  have h3 : Integrable (Set.indicator (Set.Ioi 0) (fun x : ℝ => x * (r * Real.exp (-(r * x))))) :=
    (integrable_indicator_iff measurableSet_Ioi).2 h2
  refine h3.congr (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [exponentialPDFReal_eq]
  by_cases hx : 0 < x
  · simp [Set.indicator, hx, hx.le]
  · rcases (not_lt.1 hx).eq_or_lt with h | h
    · simp [h]
    · simp [Set.indicator, hx, not_le.2 h]

/- The integrand of the family: `g ((x - q s)/(1 - q)) / (1 - q)`. -/
def Hq (ξ σ μ q x s : ℝ) : ℝ := gev ξ σ μ ((x - q * s) / (1 - q)) / (1 - q)

/- Its derivative in `q`: `(g' (z) (z - s) + g z) / (1 - q)^2`. -/
def Hq' (ξ σ μ q x s : ℝ) : ℝ :=
  (gev' ξ σ μ ((x - q * s) / (1 - q)) * ((x - q * s) / (1 - q) - s) +
    gev ξ σ μ ((x - q * s) / (1 - q))) / (1 - q) ^ 2

theorem hasDerivAt_Hq (hξ : 0 < ξ) {q : ℝ} (hq : q < 1) (x s : ℝ) :
    HasDerivAt (fun q => Hq ξ σ μ q x s) (Hq' ξ σ μ q x s) q := by
  have hd : 1 - q ≠ 0 := by linarith
  have hz : HasDerivAt (fun q : ℝ => (x - q * s) / (1 - q)) ((x - s) / (1 - q) ^ 2) q := by
    have h1 : HasDerivAt (fun q : ℝ => x - q * s) (-s) q := by
      simpa using ((hasDerivAt_id' q).mul_const s).const_sub x
    have h2 : HasDerivAt (fun q : ℝ => 1 - q) (-1) q := by
      simpa using (hasDerivAt_id' q).const_sub 1
    have := h1.div h2 hd
    refine this.congr_deriv ?_
    field_simp; ring
  have hg := (hasDerivAt_gev (σ := σ) (μ := μ) hξ ((x - q * s) / (1 - q))).comp q hz
  have hi : HasDerivAt (fun q : ℝ => 1 - q) (-1) q := by
    simpa using (hasDerivAt_id' q).const_sub 1
  have := hg.div hi hd
  have hzs : (x - q * s) / (1 - q) - s = (x - s) / (1 - q) := by field_simp; ring
  refine this.congr_deriv ?_
  unfold Hq'
  rw [hzs]
  simp only [Function.comp_apply]
  field_simp
  ring


theorem measurable_Hq (hξ : 0 < ξ) (q x : ℝ) : Measurable (fun s => Hq ξ σ μ q x s) := by
  unfold Hq
  exact ((measurable_gev hξ).comp (by fun_prop)).div_const _

theorem measurable_Hq' (hξ : 0 < ξ) (q x : ℝ) : Measurable (fun s => Hq' ξ σ μ q x s) := by
  unfold Hq'
  have h1 := measurable_gev' (σ := σ) (μ := μ) hξ
  have h2 := measurable_gev (σ := σ) (μ := μ) hξ
  exact (((h1.comp (by fun_prop : Measurable fun s : ℝ => (x - q * s) / (1 - q))).mul
    (by fun_prop)).add (h2.comp (by fun_prop))).div_const _

/- The bound for the derivative of the integrand. -/
theorem abs_Hq'_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) {q δ : ℝ} (hδ : 0 < δ)
    (hq : δ ≤ 1 - q) (x s : ℝ) :
    |Hq' ξ σ μ q x s| ≤
      (1 / σ * (25 * ((1 / ξ) + (1 + 1 / ξ)) + |1 - ξ * μ / σ| * (25 * ((1 / ξ) + (1 + 1 / ξ)))) +
        |s| * (1 / σ * (ξ / σ) * (25 * ((1 / ξ) + (1 + 1 / ξ)))) + 25 / σ) / δ ^ 2 := by
  unfold Hq'
  set z := (x - q * s) / (1 - q)
  have h2 := abs_mul_gev'_le (μ := μ) hξ hξ1 hσ z
  have h1 := abs_gev'_le (μ := μ) hξ hξ1 hσ z
  have h0 := abs_gev_le (μ := μ) hξ hξ1 hσ z
  have hpos : 0 < 1 - q := lt_of_lt_of_le hδ hq
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 - q) ^ 2)]
  have hnum : |gev' ξ σ μ z * (z - s) + gev ξ σ μ z| ≤
      (1 / σ * (25 * ((1 / ξ) + (1 + 1 / ξ)) + |1 - ξ * μ / σ| * (25 * ((1 / ξ) + (1 + 1 / ξ)))) +
        |s| * (1 / σ * (ξ / σ) * (25 * ((1 / ξ) + (1 + 1 / ξ)))) + 25 / σ) := by
    have e : gev' ξ σ μ z * (z - s) + gev ξ σ μ z =
        z * gev' ξ σ μ z - s * gev' ξ σ μ z + gev ξ σ μ z := by ring
    rw [e]
    calc _ ≤ |z * gev' ξ σ μ z| + |s * gev' ξ σ μ z| + |gev ξ σ μ z| := by
          refine (abs_add_le _ _).trans ?_
          gcongr; exact abs_sub _ _
      _ ≤ _ := by
          rw [abs_mul s]
          gcongr
  have hB := le_trans (abs_nonneg _) hnum
  have hd2 : δ ^ 2 ≤ (1 - q) ^ 2 := by gcongr
  refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left hB (by positivity) hd2


theorem abs_Hq_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) {q δ : ℝ} (hδ : 0 < δ)
    (hq : δ ≤ 1 - q) (x s : ℝ) : |Hq ξ σ μ q x s| ≤ (25 / σ) / δ := by
  unfold Hq
  have hpos : 0 < 1 - q := lt_of_lt_of_le hδ hq
  rw [abs_div, abs_of_pos hpos]
  calc _ ≤ (25 / σ) / (1 - q) := by
        gcongr; exact abs_gev_le (μ := μ) hξ hξ1 hσ _
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hδ hq

/- Differentiation of the family under the integral sign, at every `x`. -/
theorem hasDerivAt_family (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam)
    {p : ℝ} (hp1 : p < 1) (x : ℝ) :
    Integrable (fun s => exponentialPDFReal lam s * Hq' ξ σ μ p x s) ∧
      HasDerivAt (fun q => ∫ s, exponentialPDFReal lam s * Hq ξ σ μ q x s)
        (∫ s, exponentialPDFReal lam s * Hq' ξ σ μ p x s) p := by
  set δ : ℝ := (1 - p) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set w := exponentialPDFReal lam with hw
  have hw0 : ∀ s, 0 ≤ w s := exponentialPDFReal_nonneg' hlam.le
  set A := 1 / σ * (25 * ((1 / ξ) + (1 + 1 / ξ)) + |1 - ξ * μ / σ| * (25 * ((1 / ξ) + (1 + 1 / ξ))))
  set K1 := 1 / σ * (ξ / σ) * (25 * ((1 / ξ) + (1 + 1 / ξ)))
  set C := 25 / σ
  have hbound_int : Integrable (fun s => w s * ((A + C) + |s| * K1) / δ ^ 2) := by
    have h1 := (integrable_exponentialPDFReal hlam).const_mul ((A + C) / δ ^ 2)
    have h2 := ((integrable_mul_exponentialPDFReal hlam).norm.const_mul (K1 / δ ^ 2))
    refine (h1.add h2).congr (Eventually.of_forall fun s => ?_)
    have hw0' : 0 ≤ exponentialPDFReal lam s := hw0 s
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0']
    field_simp
    ring
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun q s => w s * Hq ξ σ μ q x s) (F' := fun q s => w s * Hq' ξ σ μ q x s)
    (bound := fun s => w s * ((A + C) + |s| * K1) / δ ^ 2) (Metric.ball_mem_nhds p hδ)
    ?_ ?_ ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun q =>
      ((measurable_exponentialPDFReal lam).mul (measurable_Hq hξ q x)).aestronglyMeasurable
  · have hp' : δ ≤ 1 - p := by rw [hδdef]; linarith
    refine Integrable.mono' ((integrable_exponentialPDFReal hlam).mul_const (C / δ))
      ((measurable_exponentialPDFReal lam).mul (measurable_Hq hξ p x)).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 s)]
    exact mul_le_mul_of_nonneg_left (abs_Hq_le hξ hξ1 hσ hδ hp' x s) (hw0 s)
  · exact ((measurable_exponentialPDFReal lam).mul (measurable_Hq' hξ p x)).aestronglyMeasurable
  · refine Eventually.of_forall fun s q hq => ?_
    have hq1 : δ ≤ 1 - q := by
      have := (Metric.mem_ball.1 hq); rw [Real.dist_eq, abs_lt] at this; rw [hδdef] at *; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 s)]
    have := abs_Hq'_le (μ := μ) hξ hξ1 hσ hδ hq1 x s
    calc w s * |Hq' ξ σ μ q x s| ≤ w s * ((A + |s| * K1 + C) / δ ^ 2) :=
          mul_le_mul_of_nonneg_left this (hw0 s)
      _ = _ := by ring
  · refine Eventually.of_forall fun s q hq => ?_
    have hq1 : q < 1 := by
      have := (Metric.mem_ball.1 hq); rw [Real.dist_eq, abs_lt] at this; rw [hδdef] at *; linarith
    exact (hasDerivAt_Hq hξ hq1 x s).const_mul (w s)

end Domains.Biology.ShapeConformationalRatio.GevCore
