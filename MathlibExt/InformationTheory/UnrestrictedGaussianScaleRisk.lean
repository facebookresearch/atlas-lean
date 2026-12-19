/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Matrix.Basic
import MathlibExt.MeasureTheory.Measure.PiWithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace InformationTheory

-- Doubling the standard deviation halves the density at zero.
-- Away from zero the wider Gaussian's exponential factor is larger.
private lemma pdf_scale_four {v : ℝ≥0} (hv : 0 < v) (x : ℝ) :
    gaussianPDF 0 v x ≤ 2 * gaussianPDF 0 (4 * v) x := by
  have hvr : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hroot :
      Real.sqrt (2 * Real.pi * (4 * (v : ℝ))) =
        2 * Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    rw [show 2 * Real.pi * (4 * (v : ℝ)) = 4 * (2 * Real.pi * (v : ℝ)) by ring,
      Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
    rw [(Real.sqrt_eq_iff_mul_self_eq (by norm_num : (0:ℝ) ≤ 4)
      (by norm_num : (0:ℝ) ≤ 2)).mpr (by norm_num)]
  have hnz : Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 := by positivity
  have hexp :
      Real.exp (-(x ^ 2) / (2 * (v : ℝ))) ≤
        Real.exp (-(x ^ 2) / (2 * (4 * (v : ℝ)))) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_nonneg (sq_nonneg x) hvr.le]
  have hp : gaussianPDFReal 0 v x ≤ 2 * gaussianPDFReal 0 (4 * v) x := by
    simp only [gaussianPDFReal, NNReal.coe_mul, NNReal.coe_ofNat, sub_zero, hroot]
    calc
      _ ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
            Real.exp (-(x ^ 2) / (2 * (4 * (v : ℝ)))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by field_simp [hnz]
  change ENNReal.ofReal (gaussianPDFReal 0 v x) ≤
    2 * ENNReal.ofReal (gaussianPDFReal 0 (4 * v) x)
  calc
    _ ≤ ENNReal.ofReal (2 * gaussianPDFReal 0 (4 * v) x) := ENNReal.ofReal_le_ofReal hp
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma gaussian_sample_density (ι : Type*) [Fintype ι] {v : ℝ≥0} (hv : 0 < v) :
    (Measure.pi fun _ : ι => gaussianReal 0 v) =
      (Measure.pi fun _ : ι => (volume : Measure ℝ)).withDensity
        (fun x => ∏ i, gaussianPDF 0 v (x i)) := by
  have he := gaussianReal_of_var_ne_zero 0 hv.ne'
  let _ : IsProbabilityMeasure ((volume : Measure ℝ).withDensity (gaussianPDF 0 v)) := by
    rw [← he]
    infer_instance
  rw [he]
  exact Measure.pi_withDensity (μ := fun _ : ι => (volume : Measure ℝ))
    (f := fun _ => gaussianPDF 0 v) (fun _ => measurable_gaussianPDF 0 v)

private lemma gaussian_sample_domination (ι : Type*) [Fintype ι] {v : ℝ≥0} (hv : 0 < v) :
    (Measure.pi fun _ : ι => gaussianReal 0 v) ≤
      (2 : ℝ≥0∞) ^ Fintype.card ι • (Measure.pi fun _ : ι => gaussianReal 0 (4 * v)) := by
  classical
  have hw : 0 < 4 * v := by positivity
  have hm : Measurable (fun x : ι → ℝ => ∏ i, gaussianPDF 0 (4 * v) (x i)) :=
    Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDF 0 (4 * v)).comp (measurable_pi_apply i)
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [gaussian_sample_density ι hv, gaussian_sample_density ι hw,
    smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro x
  calc
    (∏ i, gaussianPDF 0 v (x i)) ≤ ∏ i, 2 * gaussianPDF 0 (4 * v) (x i) :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le) (fun i _ => pdf_scale_four hv (x i))
    _ = _ := by simp [Finset.prod_mul_distrib]

/-- **Deterministic estimators of an isotropic Gaussian covariance have infinite worst-case
squared risk.**

Fix a sample size $n$, possibly zero, and a dimension $d>0$. For a variance $v\ge0$ the
observations are $n$ independent centered Gaussian vectors in dimension $d$ with covariance
$vI_d$, indexed by sample and coordinate, so that all $nd$ entries are independent centered
Gaussians of variance $v$ (a point mass at zero when $v=0$). Let $T$ be a deterministic
matrix-valued estimator each of whose entries is a measurable function of the observations,
and let $R(v)\in[0,\infty]$ be the expected sum of squared entrywise errors of $T$ against
$vI_d$. Then $R(v)+2^{nd}R(4v)\ge 9dv^2/2$ for every $v>0$, and the supremum of $R(v)$ over
all $v\ge0$ is infinite.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.16(a), p. 667, asks to show infinite minimax risk
without a covariance bound. The exercise's minimax framework also allows randomised estimators
and general covariances; only deterministic estimators and isotropic covariances are treated
here, and no infimum over estimators is formalised. The quantitative comparison of two
isotropic scales and the resulting infinite worst-case risk are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem unrestricted_gaussian_scale_risk {n d : ℕ} (hd : 0 < d)
    (T : (Fin n × Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hT : ∀ i j, Measurable (fun x => T x i j)) :
    let L := fun (v : ℝ≥0) (x : Fin n × Fin d → ℝ) =>
      ∑ i : Fin d, ∑ j : Fin d, (T x i j - if i = j then (v : ℝ) else 0) ^ 2
    let P := fun v : ℝ≥0 => Measure.pi fun _ : Fin n × Fin d => gaussianReal 0 v
    let R := fun v : ℝ≥0 => ∫⁻ x, ENNReal.ofReal (L v x) ∂P v
    (∀ v : ℝ≥0, 0 < v →
      ENNReal.ofReal ((d : ℝ) * (9 * (v : ℝ) ^ 2 / 2)) ≤
        R v + (2 : ℝ≥0∞) ^ (n * d) * R (4 * v)) ∧
      (⨆ v : ℝ≥0, R v) = ⊤ := by
  classical
  intro L P R
  have lm (v : ℝ≥0) : Measurable (fun x => ENNReal.ofReal (L v x)) := by
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => ((hT i j).sub measurable_const).pow_const 2
  have ln (v : ℝ≥0) (x : Fin n × Fin d → ℝ) : 0 ≤ L v x := by
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have gap (v : ℝ≥0) (x : Fin n × Fin d → ℝ) :
      (d : ℝ) * (9 * (v : ℝ) ^ 2 / 2) ≤ L v x + L (4 * v) x := by
    let e (w : ℝ≥0) (i j : Fin d) :=
      (T x i j - if i = j then (w : ℝ) else 0) ^ 2
    have cell (i j : Fin d) :
        (if i = j then 9 * (v : ℝ) ^ 2 / 2 else 0) ≤ e v i j + e (4 * v) i j := by
      by_cases h : i = j
      · subst j
        simp only [e, eq_self, ite_true, NNReal.coe_mul, NNReal.coe_ofNat]
        nlinarith only [sq_nonneg (T x i i - (5 / 2 : ℝ) * (v : ℝ))]
      · simp only [e, ite_eq_right h, sub_zero]
        positivity
    calc
      _ = ∑ i : Fin d, ∑ j : Fin d, if i = j then 9 * (v : ℝ) ^ 2 / 2 else 0 := by
        simp
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, (e v i j + e (4 * v) i j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => cell i j
      _ = _ := by simp only [L, e, Finset.sum_add_distrib]
  have pair (v : ℝ≥0) (hv : 0 < v) :
      ENNReal.ofReal ((d : ℝ) * (9 * (v : ℝ) ^ 2 / 2)) ≤
        R v + (2 : ℝ≥0∞) ^ (n * d) * R (4 * v) := by
    have dom : P v ≤ (2 : ℝ≥0∞) ^ (n * d) • P (4 * v) := by
      simpa only [P, Fintype.card_prod, Fintype.card_fin] using
        gaussian_sample_domination (Fin n × Fin d) hv
    have other :
        (∫⁻ x, ENNReal.ofReal (L (4 * v) x) ∂P v) ≤
          (2 : ℝ≥0∞) ^ (n * d) * R (4 * v) := by
      calc
        _ ≤ ∫⁻ x, ENNReal.ofReal (L (4 * v) x)
            ∂((2 : ℝ≥0∞) ^ (n * d) • P (4 * v)) :=
          lintegral_mono' dom le_rfl
        _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]
    calc
      _ = ∫⁻ _x : Fin n × Fin d → ℝ,
            ENNReal.ofReal ((d : ℝ) * (9 * (v : ℝ) ^ 2 / 2)) ∂P v := by simp [P]
      _ ≤ ∫⁻ x, ENNReal.ofReal (L v x) + ENNReal.ofReal (L (4 * v) x) ∂P v := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [← ENNReal.ofReal_add (ln v x) (ln (4 * v) x)]
        exact ENNReal.ofReal_le_ofReal (gap v x)
      _ = R v + ∫⁻ x, ENNReal.ofReal (L (4 * v) x) ∂P v :=
        lintegral_add_left (lm v) _
      _ ≤ _ := add_le_add_right other _
  refine ⟨pair, ?_⟩
  by_contra hfin
  let M := (⨆ v : ℝ≥0, R v).toReal
  let c : ℝ := 2 ^ (n * d)
  let B : ℝ := (1 + c) * M
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hB : 0 ≤ B := mul_nonneg (by linarith) hM
  have ub (w : ℝ≥0) : R w ≤ ENNReal.ofReal M := by
    change R w ≤ ENNReal.ofReal ((⨆ v : ℝ≥0, R v).toReal)
    rw [ENNReal.ofReal_toReal hfin]
    exact le_iSup R w
  have coeff : ENNReal.ofReal c = (2 : ℝ≥0∞) ^ (n * d) := by
    dsimp only [c]
    rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  let v : ℝ≥0 := ⟨B + 1, by linarith⟩
  have hv : 0 < v := NNReal.coe_pos.mp (show 0 < B + 1 by linarith)
  have H : ENNReal.ofReal ((d : ℝ) * (9 * (v : ℝ) ^ 2 / 2)) ≤ ENNReal.ofReal B := by
    calc
      _ ≤ _ := pair v hv
      _ ≤ ENNReal.ofReal M + ENNReal.ofReal c * ENNReal.ofReal M := by
        rw [coeff]
        exact add_le_add (ub v) (mul_le_mul_right (ub (4 * v)) _)
      _ = _ := by
        rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add hM (mul_nonneg hc hM)]
        congr 1
        dsimp only [B]
        ring
  have Hreal := (ENNReal.ofReal_le_ofReal_iff hB).mp H
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have small : 9 * (B + 1) ^ 2 / 2 ≤ B := by
    have h := mul_le_mul_of_nonneg_right hd1 (show 0 ≤ 9 * (v : ℝ) ^ 2 / 2 by positivity)
    rw [one_mul] at h
    exact h.trans Hreal
  nlinarith only [small, hB, sq_nonneg B]

end InformationTheory
