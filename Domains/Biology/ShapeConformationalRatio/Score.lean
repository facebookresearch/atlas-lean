/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Family

/-! # The score of the family has mean zero -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.GevCore

variable {lam r ξ σ μ : ℝ}

/- The numerator in `Hq'`, as a function of `z`. -/
def Phi (ξ σ μ s z : ℝ) : ℝ := gev' ξ σ μ z * (z - s) + gev ξ σ μ z

theorem Hq'_eq (p x s : ℝ) :
    Hq' ξ σ μ p x s = Phi ξ σ μ s ((x - p * s) / (1 - p)) / (1 - p) ^ 2 := rfl

theorem integrable_Phi (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (s : ℝ) :
    Integrable (Phi ξ σ μ s) := by
  have h1 := integrable_mul_gev' (μ := μ) hξ hξ1 hσ
  have h2 := (integrable_gev' (μ := μ) hξ hξ1 hσ).const_mul s
  have h3 := integrable_gev (μ := μ) hξ hξ1 hσ
  refine ((h1.sub h2).add h3).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Phi]; ring

theorem integral_Phi (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (s : ℝ) :
    ∫ z, Phi ξ σ μ s z = 0 := by
  have h1 := integrable_mul_gev' (μ := μ) hξ hξ1 hσ
  have h2 := (integrable_gev' (μ := μ) hξ hξ1 hσ).const_mul s
  have h3 := integrable_gev (μ := μ) hξ hξ1 hσ
  have e2 : ∫ z, Phi ξ σ μ s z = ∫ z, ((z * gev' ξ σ μ z - s * gev' ξ σ μ z) + gev ξ σ μ z) := by
    congr 1; funext z; simp only [Phi]; ring
  have h12 : Integrable (fun z => z * gev' ξ σ μ z - s * gev' ξ σ μ z) := h1.sub h2
  rw [e2, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
    integral_mul_gev' hξ hξ1 hσ, integral_gev' hξ hξ1 hσ, integral_gev hξ hξ1 hσ]
  ring

theorem integrable_Hq'_x (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) {p : ℝ} (hp : p < 1) (s : ℝ) :
    Integrable (fun x => Hq' ξ σ μ p x s) := by
  have hα : (1 / (1 - p)) ≠ 0 := by
    have : 0 < 1 - p := by linarith
    positivity
  have := (integrable_affine (integrable_Phi (μ := μ) hξ hξ1 hσ s) hα (-(p * s) / (1 -
      p))).div_const
    ((1 - p) ^ 2)
  refine this.congr (Eventually.of_forall fun x => ?_)
  have h1p : (1 - p) ≠ 0 := by linarith
  simp only [Hq'_eq]
  congr 2; field_simp; ring

theorem integral_Hq'_x (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) {p : ℝ} (hp : p < 1) (s : ℝ) :
    ∫ x, Hq' ξ σ μ p x s = 0 := by
  have h1p : (1 - p) ≠ 0 := by linarith
  have hα : (1 / (1 - p)) ≠ 0 := by
    have : 0 < 1 - p := by linarith
    positivity
  have e : (fun x => Hq' ξ σ μ p x s) =
      fun x => (fun z => Phi ξ σ μ s z / (1 - p) ^ 2) (1 / (1 - p) * x + (-(p * s) / (1 - p))) := by
    funext x; simp only [Hq'_eq]; congr 2; field_simp; ring
  rw [e, integral_affine (fun z => Phi ξ σ μ s z / (1 - p) ^ 2) hα (-(p * s) / (1 - p)),
    integral_div, integral_Phi hξ hξ1 hσ]; simp


theorem measurable_Hq'_prod (hξ : 0 < ξ) (p : ℝ) :
    Measurable (fun z : ℝ × ℝ => Hq' ξ σ μ p z.1 z.2) := by
  unfold Hq'
  have h1 := measurable_gev' (σ := σ) (μ := μ) hξ
  have h2 := measurable_gev (σ := σ) (μ := μ) hξ
  have hz : Measurable fun z : ℝ × ℝ => (z.1 - p * z.2) / (1 - p) := by fun_prop
  exact (((h1.comp hz).mul (hz.sub measurable_snd)).add (h2.comp hz)).div_const _

/- The `L¹` size in `x` of `Φ_s`, bounded affinely in `|s|`. -/
theorem integral_abs_Phi_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (s : ℝ) :
    ∫ z, |Phi ξ σ μ s z| ≤ ((∫ z, |z * gev' ξ σ μ z|) + ∫ z, |gev ξ σ μ z|) +
      |s| * ∫ z, |gev' ξ σ μ z| := by
  have h1 := (integrable_mul_gev' (μ := μ) hξ hξ1 hσ).abs
  have h2 := (integrable_gev' (μ := μ) hξ hξ1 hσ).abs
  have h3 := (integrable_gev (μ := μ) hξ hξ1 hσ).abs
  have hP := (integrable_Phi (μ := μ) hξ hξ1 hσ s).abs
  have hb : Integrable (fun z => |z * gev' ξ σ μ z| + |s| * |gev' ξ σ μ z| + |gev ξ σ μ z|) :=
    (h1.add (h2.const_mul |s|)).add h3
  calc ∫ z, |Phi ξ σ μ s z| ≤ ∫ z, (|z * gev' ξ σ μ z| + |s| * |gev' ξ σ μ z| + |gev ξ σ μ z|) := by
        refine integral_mono hP hb fun z => ?_
        have e : Phi ξ σ μ s z = z * gev' ξ σ μ z - s * gev' ξ σ μ z + gev ξ σ μ z := by
          simp only [Phi]; ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_mul s]
    _ = _ := by
        have h2' : Integrable (fun z => |s| * |gev' ξ σ μ z|) := h2.const_mul |s|
        have h12 : Integrable (fun z => |z * gev' ξ σ μ z| + |s| * |gev' ξ σ μ z|) := h1.add h2'
        rw [integral_add h12 h3, integral_add h1 h2', integral_const_mul]
        ring


theorem integral_abs_Hq'_x (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) {p : ℝ} (hp : p < 1) (s : ℝ) :
    ∫ x, |Hq' ξ σ μ p x s| ≤
      (((∫ z, |z * gev' ξ σ μ z|) + ∫ z, |gev ξ σ μ z|) + |s| * ∫ z, |gev' ξ σ μ z|) /
        (1 - p) := by
  have h1p : 0 < 1 - p := by linarith
  have hα : (1 / (1 - p)) ≠ 0 := by positivity
  have e : (fun x => |Hq' ξ σ μ p x s|) =
      fun x => (fun z => |Phi ξ σ μ s z| / (1 - p) ^ 2)
        (1 / (1 - p) * x + (-(p * s) / (1 - p))) := by
    funext x
    simp only [Hq'_eq]
    rw [abs_div, abs_of_pos (by positivity : 0 < (1 - p) ^ 2)]
    congr 3; field_simp; ring
  rw [e, integral_affine (fun z => |Phi ξ σ μ s z| / (1 - p) ^ 2) hα (-(p * s) / (1 - p)),
    integral_div]
  have : |(1 / (1 - p))⁻¹| = 1 - p := by
    rw [one_div, inv_inv]; exact abs_of_pos h1p
  rw [this]
  have hb := integral_abs_Phi_le (μ := μ) hξ hξ1 hσ s
  calc (1 - p) * ((∫ z, |Phi ξ σ μ s z|) / (1 - p) ^ 2)
      = (∫ z, |Phi ξ σ μ s z|) / (1 - p) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hb h1p.le

theorem integrable_family_prod (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam)
    {p : ℝ} (hp : p < 1) :
    Integrable (fun z : ℝ × ℝ => exponentialPDFReal lam z.2 * Hq' ξ σ μ p z.1 z.2)
      (volume.prod volume) := by
  have hmeas : Measurable (fun z : ℝ × ℝ => exponentialPDFReal lam z.2 * Hq' ξ σ μ p z.1 z.2) :=
    ((measurable_exponentialPDFReal lam).comp measurable_snd).mul (measurable_Hq'_prod hξ p)
  have hw0 : ∀ s, 0 ≤ exponentialPDFReal lam s := exponentialPDFReal_nonneg' hlam.le
  have h1p : 0 < 1 - p := by linarith
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun s => ?_, ?_⟩
  · change Integrable (fun x : ℝ => exponentialPDFReal lam s * Hq' ξ σ μ p x s)
    exact (integrable_Hq'_x (μ := μ) hξ hξ1 hσ hp s).const_mul _
  · set a0 := (∫ z, |z * gev' ξ σ μ z|) + ∫ z, |gev ξ σ μ z|
    set a1 := ∫ z, |gev' ξ σ μ z|
    have hbound : Integrable (fun s => (exponentialPDFReal lam s * (a0 + |s| * a1)) / (1 - p)) := by
      have h1 := (integrable_exponentialPDFReal hlam).const_mul (a0 / (1 - p))
      have h2 := (integrable_mul_exponentialPDFReal hlam).norm.const_mul (a1 / (1 - p))
      refine (h1.add h2).congr (Eventually.of_forall fun s => ?_)
      have hw0' := hw0 s
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0']
      field_simp
    refine Integrable.mono' hbound ?_ (Eventually.of_forall fun s => ?_)
    · exact (hmeas.stronglyMeasurable.norm.integral_prod_left).aestronglyMeasurable
    · have hw0' := hw0 s
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0']
      rw [integral_const_mul]
      have := integral_abs_Hq'_x (μ := μ) hξ hξ1 hσ hp s
      calc exponentialPDFReal lam s * ∫ x, |Hq' ξ σ μ p x s|
          ≤ exponentialPDFReal lam s * ((a0 + |s| * a1) / (1 - p)) :=
            mul_le_mul_of_nonneg_left this hw0'
        _ = _ := by ring

/- The score has mean zero. -/
theorem integral_family_deriv (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam)
    {p : ℝ} (hp : p < 1) :
    ∫ x, ∫ s, exponentialPDFReal lam s * Hq' ξ σ μ p x s = 0 := by
  have hf := integrable_family_prod (lam := lam) (μ := μ) hξ hξ1 hσ hlam hp
  have := integral_integral_swap (f := fun x s => exponentialPDFReal lam s * Hq' ξ σ μ p x s)
    (μ := volume) (ν := volume) hf
  rw [this]
  simp [integral_const_mul, integral_Hq'_x hξ hξ1 hσ hp]

end Domains.Biology.ShapeConformationalRatio.GevCore
