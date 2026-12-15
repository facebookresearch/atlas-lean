/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.GevScore

/-! # Finiteness of the Fisher information of the family -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.GevCore

variable {lam r ξ σ μ : ℝ}

theorem Rg_nonneg (hσ : 0 < σ) (z : ℝ) : 0 ≤ Rg ξ σ μ z :=
  div_nonneg (sq_nonneg _) (gev_nonneg hσ z)

/- The pointwise bound for the joint Fisher integrand. -/
theorem sc_le (hσ : 0 < σ) {p : ℝ} (hp : p < 1) (x s : ℝ) :
    Hq' ξ σ μ p x s ^ 2 / Hq ξ σ μ p x s ≤
      ((4 * ((x - p * s) / (1 - p)) ^ 2 + 4 * s ^ 2) * Rg ξ σ μ ((x - p * s) / (1 - p)) +
        2 * gev ξ σ μ ((x - p * s) / (1 - p))) / (1 - p) ^ 3 := by
  have h1p : 0 < 1 - p := by linarith
  set z := (x - p * s) / (1 - p) with hz
  have hR := Rg_nonneg (ξ := ξ) (μ := μ) hσ z
  have hg0 := gev_nonneg (ξ := ξ) (μ := μ) hσ z
  by_cases hg : gev ξ σ μ z = 0
  · have : Hq ξ σ μ p x s = 0 := by simp [Hq, ← hz, hg]
    rw [this, div_zero]
    positivity
  · have hgpos : 0 < gev ξ σ μ z := lt_of_le_of_ne hg0 (Ne.symm hg)
    have e : Hq' ξ σ μ p x s ^ 2 / Hq ξ σ μ p x s =
        (gev' ξ σ μ z * (z - s) + gev ξ σ μ z) ^ 2 / gev ξ σ μ z / (1 - p) ^ 3 := by
      simp only [Hq', Hq, ← hz]
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hgpos]
    have hRg : Rg ξ σ μ z * gev ξ σ μ z = gev' ξ σ μ z ^ 2 := by
      unfold Rg; field_simp
    have : (gev' ξ σ μ z * (z - s) + gev ξ σ μ z) ^ 2 ≤
        2 * (gev' ξ σ μ z ^ 2 * (z - s) ^ 2) + 2 * gev ξ σ μ z ^ 2 := by
      nlinarith [sq_nonneg (gev' ξ σ μ z * (z - s) - gev ξ σ μ z)]
    refine this.trans ?_
    rw [← hRg]
    have hzs : (z - s) ^ 2 ≤ 2 * z ^ 2 + 2 * s ^ 2 := by nlinarith [sq_nonneg (z + s)]
    nlinarith [mul_nonneg hR hgpos.le, mul_nonneg (mul_nonneg hR hgpos.le) (sq_nonneg (z - s)),
      mul_le_mul_of_nonneg_left hzs (mul_nonneg hR hgpos.le), sq_nonneg (gev ξ σ μ z)]


/- Cauchy–Schwarz for a weight `u ≥ 0`: `(∫ u r)² / ∫ u ≤ ∫ u r²`, as an inequality in `ℝ≥0∞`
without any integrability assumption on `u r²`. -/
theorem cs_lintegral {u v r : ℝ → ℝ} (hu0 : ∀ s, 0 ≤ u s) (hu : Integrable u) (hv : Integrable v)
    (hr : Measurable r) (hvr : ∀ s, v s = u s * r s) :
    ENNReal.ofReal ((∫ s, v s) ^ 2 / ∫ s, u s) ≤ ∫⁻ s, ENNReal.ofReal (u s * r s ^ 2) := by
  by_cases hfin : ∫⁻ s, ENNReal.ofReal (u s * r s ^ 2) = ⊤
  · rw [hfin]; exact le_top
  have hmeas : AEStronglyMeasurable (fun s => u s * r s ^ 2) volume :=
    hu.aestronglyMeasurable.mul (hr.pow_const 2).aestronglyMeasurable
  have hw : Integrable (fun s => u s * r s ^ 2) := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun s => mul_nonneg (hu0 s) (sq_nonneg
        _))]
    exact lt_top_iff_ne_top.2 hfin
  rw [← ofReal_integral_eq_lintegral_ofReal hw
    (Eventually.of_forall fun s => mul_nonneg (hu0 s) (sq_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Cauchy–Schwarz via the discriminant
  have hvu : ∫ s, v s = ∫ s, u s * r s := by congr 1; funext s; exact hvr s
  have hur : Integrable (fun s => u s * r s) := hv.congr (Eventually.of_forall hvr)
  have hdisc := discrim_le_zero (K := ℝ) (a := ∫ s, u s) (b := -2 * ∫ s, u s * r s)
    (c := ∫ s, u s * r s ^ 2) fun t => by
      have hi : ∫ s, u s * (r s - t) ^ 2 =
          (∫ s, u s) * (t * t) + (-2 * ∫ s, u s * r s) * t + ∫ s, u s * r s ^ 2 := by
        have e : (fun s => u s * (r s - t) ^ 2) =
            fun s => (t * t) * u s + (-2 * t) * (u s * r s) + u s * r s ^ 2 := by
          funext s; ring
        have h1 : Integrable (fun s => (t * t) * u s) := hu.const_mul _
        have h2 : Integrable (fun s => (-2 * t) * (u s * r s)) := hur.const_mul _
        have h12 : Integrable (fun s => (t * t) * u s + (-2 * t) * (u s * r s)) := h1.add h2
        rw [e, integral_add h12 hw, integral_add h1 h2, integral_const_mul,
          integral_const_mul]
        ring
      rw [← hi]
      exact integral_nonneg fun s => mul_nonneg (hu0 s) (sq_nonneg _)
  rw [discrim] at hdisc
  have hu1 : 0 ≤ ∫ s, u s := integral_nonneg hu0
  rw [hvu]
  rcases hu1.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact integral_nonneg fun s => mul_nonneg (hu0 s) (sq_nonneg _)
  · rw [div_le_iff₀ hpos]
    nlinarith


theorem Hq_nonneg (hσ : 0 < σ) {p : ℝ} (hp : p < 1) (x s : ℝ) : 0 ≤ Hq ξ σ μ p x s :=
  div_nonneg (gev_nonneg hσ _) (by linarith)

theorem Hq'_eq_zero_of_Hq_eq_zero (hσ : 0 < σ) {p : ℝ} (hp : p < 1) {x s : ℝ}
    (h : Hq ξ σ μ p x s = 0) : Hq' ξ σ μ p x s = 0 := by
  have h1p : 1 - p ≠ 0 := by linarith
  have hg : gev ξ σ μ ((x - p * s) / (1 - p)) = 0 := by
    unfold Hq at h
    rcases div_eq_zero_iff.1 h with h | h
    · exact h
    · exact absurd h h1p
  unfold Hq'
  rw [gev'_eq_zero_of_gev_eq_zero hσ hg, hg]; simp

theorem measurable_Hq_prod (hξ : 0 < ξ) (p : ℝ) :
    Measurable (fun z : ℝ × ℝ => Hq ξ σ μ p z.1 z.2) := by
  unfold Hq
  have hz : Measurable fun z : ℝ × ℝ => (z.1 - p * z.2) / (1 - p) := by fun_prop
  exact ((measurable_gev (σ := σ) (μ := μ) hξ).comp hz).div_const _

/- The joint Fisher integrand. -/
def sc (ξ σ μ p x s : ℝ) : ℝ := Hq' ξ σ μ p x s ^ 2 / Hq ξ σ μ p x s

theorem sc_nonneg (hσ : 0 < σ) {p : ℝ} (hp : p < 1) (x s : ℝ) : 0 ≤ sc ξ σ μ p x s :=
  div_nonneg (sq_nonneg _) (Hq_nonneg hσ hp x s)

theorem measurable_sc_prod (hξ : 0 < ξ) (p : ℝ) :
    Measurable (fun z : ℝ × ℝ => sc ξ σ μ p z.1 z.2) :=
  ((measurable_Hq'_prod hξ p).pow_const 2).div (measurable_Hq_prod hξ p)

theorem integrable_w_Hq (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam) {p : ℝ}
    (hp : p < 1) (x : ℝ) :
    Integrable (fun s => exponentialPDFReal lam s * Hq ξ σ μ p x s) := by
  have h1p : 0 < 1 - p := by linarith
  refine Integrable.mono' ((integrable_exponentialPDFReal hlam).mul_const ((25 / σ) / (1 - p)))
    ((measurable_exponentialPDFReal lam).mul (measurable_Hq hξ p x)).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  have hw0 := exponentialPDFReal_nonneg' hlam.le s
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
  exact mul_le_mul_of_nonneg_left (abs_Hq_le hξ hξ1 hσ h1p le_rfl x s) hw0

/- The bound for the joint Fisher integrand integrates in `x`. -/
theorem integral_sc_bound (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) {p : ℝ} (hp : p < 1) (s : ℝ) :
    Integrable (fun x => ((4 * ((x - p * s) / (1 - p)) ^ 2 + 4 * s ^ 2) *
        Rg ξ σ μ ((x - p * s) / (1 - p)) + 2 * gev ξ σ μ ((x - p * s) / (1 - p))) / (1 - p) ^ 3) ∧
    ∫ x, ((4 * ((x - p * s) / (1 - p)) ^ 2 + 4 * s ^ 2) *
        Rg ξ σ μ ((x - p * s) / (1 - p)) + 2 * gev ξ σ μ ((x - p * s) / (1 - p))) / (1 - p) ^ 3 =
      (4 * (∫ z, z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * (∫ z, Rg ξ σ μ z) + 2) / (1 - p) ^ 2 := by
  have h1p : 0 < 1 - p := by linarith
  have hα : (1 / (1 - p)) ≠ 0 := by positivity
  set F : ℝ → ℝ := fun z => ((4 * z ^ 2 + 4 * s ^ 2) * Rg ξ σ μ z + 2 * gev ξ σ μ z) / (1 - p) ^ 3
    with hF
  have hFi : Integrable F := by
    have a1 := (integrable_sq_mul_Rg (μ := μ) hξ hξ1 hσ).const_mul 4
    have a2 := (integrable_Rg (μ := μ) hξ hξ1 hσ).const_mul (4 * s ^ 2)
    have a3 := (integrable_gev (μ := μ) hξ hξ1 hσ).const_mul 2
    refine (((a1.add a2).add a3).div_const ((1 - p) ^ 3)).congr (Eventually.of_forall fun z => ?_)
    simp only [hF, Pi.add_apply]; ring
  have e : (fun x => ((4 * ((x - p * s) / (1 - p)) ^ 2 + 4 * s ^ 2) *
        Rg ξ σ μ ((x - p * s) / (1 - p)) + 2 * gev ξ σ μ ((x - p * s) / (1 - p))) / (1 - p) ^ 3) =
      fun x => F (1 / (1 - p) * x + (-(p * s) / (1 - p))) := by
    funext x; simp only [hF]; congr 4 <;> field_simp <;> ring
  rw [e]
  refine ⟨integrable_affine hFi hα _, ?_⟩
  rw [integral_affine F hα]
  have : |(1 / (1 - p))⁻¹| = 1 - p := by rw [one_div, inv_inv]; exact abs_of_pos h1p
  rw [this]
  have hF' : ∫ z, F z = (4 * (∫ z, z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * (∫ z, Rg ξ σ μ z) + 2) /
      (1 - p) ^ 3 := by
    have a1 := (integrable_sq_mul_Rg (μ := μ) hξ hξ1 hσ).const_mul 4
    have a2 := (integrable_Rg (μ := μ) hξ hξ1 hσ).const_mul (4 * s ^ 2)
    have a3 := (integrable_gev (μ := μ) hξ hξ1 hσ).const_mul 2
    have e2 : F = fun z => (4 * (z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * Rg ξ σ μ z +
        2 * gev ξ σ μ z) / (1 - p) ^ 3 := by funext z; simp only [hF]; ring
    have a12 : Integrable (fun z => 4 * (z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * Rg ξ σ μ z) := a1.add a2
    rw [e2, integral_div, integral_add a12 a3, integral_add a1 a2, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_gev hξ hξ1 hσ]
    ring
  rw [hF']
  field_simp


theorem integrable_sq_mul_exponentialPDFReal (hr : 0 < r) :
    Integrable (fun s => s ^ 2 * exponentialPDFReal r s) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-r * x ^ (1 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos hr
  have h2 : IntegrableOn (fun x : ℝ => x ^ 2 * (r * Real.exp (-(r * x)))) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (h1.const_mul r) (fun x _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, Real.rpow_two]; ring_nf
  have h3 : Integrable (Set.indicator (Set.Ioi 0) (fun x : ℝ => x ^ 2 * (r * Real.exp (-(r * x)))))
      :=
    (integrable_indicator_iff measurableSet_Ioi).2 h2
  refine h3.congr (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [exponentialPDFReal_eq]
  by_cases hx : 0 < x
  · simp [Set.indicator, hx, hx.le]
  · rcases (not_lt.1 hx).eq_or_lt with h | h
    · simp [h]
    · simp [Set.indicator, hx, not_le.2 h]


/- The density of the weighted sum, as an integral over the exponential variable. -/
def fam (lam ξ σ μ q x : ℝ) : ℝ := ∫ s, exponentialPDFReal lam s * Hq ξ σ μ q x s

/- Its derivative in `q`. -/
def fam' (lam ξ σ μ q x : ℝ) : ℝ := ∫ s, exponentialPDFReal lam s * Hq' ξ σ μ q x s

theorem measurable_fam (hξ : 0 < ξ) (p : ℝ) : Measurable (fam lam ξ σ μ p) := by
  have : Measurable (fun z : ℝ × ℝ => exponentialPDFReal lam z.2 * Hq ξ σ μ p z.1 z.2) :=
    ((measurable_exponentialPDFReal lam).comp measurable_snd).mul (measurable_Hq_prod hξ p)
  exact (this.stronglyMeasurable.integral_prod_right (f := fun x s =>
    exponentialPDFReal lam s * Hq ξ σ μ p x s)).measurable

theorem measurable_fam' (hξ : 0 < ξ) (p : ℝ) : Measurable (fam' lam ξ σ μ p) := by
  have : Measurable (fun z : ℝ × ℝ => exponentialPDFReal lam z.2 * Hq' ξ σ μ p z.1 z.2) :=
    ((measurable_exponentialPDFReal lam).comp measurable_snd).mul (measurable_Hq'_prod hξ p)
  exact (this.stronglyMeasurable.integral_prod_right (f := fun x s =>
    exponentialPDFReal lam s * Hq' ξ σ μ p x s)).measurable

theorem fam_nonneg (hσ : 0 < σ) (hlam : 0 < lam) {p : ℝ} (hp : p < 1) (x : ℝ) :
    0 ≤ fam lam ξ σ μ p x :=
  integral_nonneg fun s => mul_nonneg (exponentialPDFReal_nonneg' hlam.le s) (Hq_nonneg hσ hp x s)

theorem cs_family (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam) {p : ℝ}
    (hp : p < 1) (x : ℝ) :
    ENNReal.ofReal (fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x) ≤
      ∫⁻ s, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) := by
  have hw0 : ∀ s, 0 ≤ exponentialPDFReal lam s := exponentialPDFReal_nonneg' hlam.le
  have := cs_lintegral (u := fun s => exponentialPDFReal lam s * Hq ξ σ μ p x s)
    (v := fun s => exponentialPDFReal lam s * Hq' ξ σ μ p x s)
    (r := fun s => Hq' ξ σ μ p x s / Hq ξ σ μ p x s)
    (fun s => mul_nonneg (hw0 s) (Hq_nonneg hσ hp x s))
    (integrable_w_Hq (μ := μ) hξ hξ1 hσ hlam hp x)
    (hasDerivAt_family hξ hξ1 hσ hlam hp x).1
    ((measurable_Hq' hξ p x).div (measurable_Hq hξ p x))
    (fun s => by
      by_cases h : Hq ξ σ μ p x s = 0
      · simp [h, Hq'_eq_zero_of_Hq_eq_zero hσ hp h]
      · field_simp)
  refine this.trans (le_of_eq ?_)
  congr 1; funext s
  congr 1
  by_cases h : Hq ξ σ μ p x s = 0
  · simp [sc, h]
  · simp only [sc]; field_simp

theorem lintegral_x_sc_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam) {p : ℝ}
    (hp : p < 1) (s : ℝ) :
    ∫⁻ x, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) ≤
      ENNReal.ofReal (exponentialPDFReal lam s *
        ((4 * (∫ z, z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * (∫ z, Rg ξ σ μ z) + 2) / (1 - p) ^ 2)) := by
  have h1p : 0 < 1 - p := by linarith
  have hw0 : 0 ≤ exponentialPDFReal lam s := exponentialPDFReal_nonneg' hlam.le s
  obtain ⟨hbi, hbint⟩ := integral_sc_bound (μ := μ) hξ hξ1 hσ hp s
  have hscm : Measurable (fun x => sc ξ σ μ p x s) := by
    have h := measurable_sc_prod (ξ := ξ) (σ := σ) (μ := μ) hξ p
    exact h.comp (f := fun x : ℝ => (x, s)) (measurable_id.prodMk measurable_const)
  have hbn : ∀ x, 0 ≤ ((4 * ((x - p * s) / (1 - p)) ^ 2 + 4 * s ^ 2) *
      Rg ξ σ μ ((x - p * s) / (1 - p)) + 2 * gev ξ σ μ ((x - p * s) / (1 - p))) / (1 - p) ^ 3 :=
    fun x => by
      have h1 := Rg_nonneg (ξ := ξ) (μ := μ) hσ ((x - p * s) / (1 - p))
      have h2 := gev_nonneg (ξ := ξ) (μ := μ) hσ ((x - p * s) / (1 - p))
      positivity
  have hBn : 0 ≤ (4 * (∫ z, z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * (∫ z, Rg ξ σ μ z) + 2) / (1 - p) ^ 2
      := by
    have a : 0 ≤ ∫ z : ℝ, z ^ 2 * Rg ξ σ μ z :=
      integral_nonneg fun z : ℝ => mul_nonneg (sq_nonneg z) (Rg_nonneg hσ z)
    have b : 0 ≤ ∫ z : ℝ, Rg ξ σ μ z := integral_nonneg fun z : ℝ => Rg_nonneg hσ z
    positivity
  calc ∫⁻ x, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s)
      = ∫⁻ x, ENNReal.ofReal (exponentialPDFReal lam s) * ENNReal.ofReal (sc ξ σ μ p x s) := by
        congr 1; funext x; rw [ENNReal.ofReal_mul hw0]
    _ = ENNReal.ofReal (exponentialPDFReal lam s) * ∫⁻ x, ENNReal.ofReal (sc ξ σ μ p x s) := by
        rw [lintegral_const_mul _ (hscm.ennreal_ofReal)]
    _ ≤ ENNReal.ofReal (exponentialPDFReal lam s) * ∫⁻ x, ENNReal.ofReal (((4 * ((x - p * s) /
          (1 - p)) ^ 2 + 4 * s ^ 2) * Rg ξ σ μ ((x - p * s) / (1 - p)) +
          2 * gev ξ σ μ ((x - p * s) / (1 - p))) / (1 - p) ^ 3) := by
        exact mul_le_mul' le_rfl (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (sc_le hσ hp x
            s))
    _ = ENNReal.ofReal (exponentialPDFReal lam s) * ENNReal.ofReal
          ((4 * (∫ z, z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * (∫ z, Rg ξ σ μ z) + 2) / (1 - p) ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hbi (Eventually.of_forall hbn), hbint]
    _ = _ := by rw [ENNReal.ofReal_mul hw0]

/- Finiteness of the Fisher information of the family. -/
theorem integrable_fisher (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam) {p : ℝ}
    (hp : p < 1) :
    Integrable (fun x => fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x) := by
  have h1p : 0 < 1 - p := by linarith
  set J2 := ∫ z, z ^ 2 * Rg ξ σ μ z with hJ2
  set J0 := ∫ z, Rg ξ σ μ z with hJ0
  have hmeasF : Measurable (fun x => fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x) :=
    ((measurable_fam' hξ p).pow_const 2).div (measurable_fam hξ p)
  have hnn : ∀ x, 0 ≤ fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x := fun x =>
    div_nonneg (sq_nonneg _) (fam_nonneg hσ hlam hp x)
  have hBint : Integrable (fun s => exponentialPDFReal lam s *
      ((4 * J2 + 4 * s ^ 2 * J0 + 2) / (1 - p) ^ 2)) := by
    have a1 := (integrable_exponentialPDFReal hlam).const_mul ((4 * J2 + 2) / (1 - p) ^ 2)
    have a2 := (integrable_sq_mul_exponentialPDFReal hlam).const_mul (4 * J0 / (1 - p) ^ 2)
    refine (a1.add a2).congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.add_apply]; ring
  have hjm : Measurable (Function.uncurry fun (x : ℝ) (s : ℝ) =>
      ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s)) := by
    have : Measurable (fun z : ℝ × ℝ => exponentialPDFReal lam z.2 * sc ξ σ μ p z.1 z.2) :=
      ((measurable_exponentialPDFReal lam).comp measurable_snd).mul (measurable_sc_prod hξ p)
    exact this.ennreal_ofReal
  have hfin : ∫⁻ x, ENNReal.ofReal (fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x) < ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal (fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x)
        ≤ ∫⁻ x, ∫⁻ s, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) :=
          lintegral_mono (cs_family hξ hξ1 hσ hlam hp)
      _ = ∫⁻ s, ∫⁻ x, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) :=
          lintegral_lintegral_swap hjm.aemeasurable
      _ ≤ ∫⁻ s, ENNReal.ofReal (exponentialPDFReal lam s *
            ((4 * J2 + 4 * s ^ 2 * J0 + 2) / (1 - p) ^ 2)) :=
          lintegral_mono (lintegral_x_sc_le hξ hξ1 hσ hlam hp)
      _ < ⊤ := hBint.lintegral_lt_top
  refine ⟨hmeasF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
  exact hfin

end Domains.Biology.ShapeConformationalRatio.GevCore
