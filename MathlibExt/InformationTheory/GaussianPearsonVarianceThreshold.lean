/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.InformationTheory.RenyiDivergence

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open MathlibExt.InformationTheory.RenyiDivergence
  (renyiMoment renyiMoment_withDensity)

namespace InformationTheory

noncomputable section

private def ratioIntegrand (m : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  (gaussianPDFReal m v x)^2 / gaussianPDFReal 0 1 x

-- Keep the integral nonnegative and extended-valued. In particular a
-- divergent integral will not be assigned the Bochner default value zero.
private lemma moment_as_density (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    renyiMoment (gaussianReal m v) (gaussianReal 0 1) 2 =
      ∫⁻ x : ℝ, ENNReal.ofReal (ratioIntegrand m v x) := by
  rw [gaussianReal_of_var_ne_zero m hv,
    gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    renyiMoment_withDensity volume
      (measurable_gaussianPDF m v) (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_ne_top)
      (ae_of_all _ fun x => (gaussianPDF_pos 0 one_ne_zero x).ne')
      (ae_of_all _ fun _ => gaussianPDF_ne_top) (by norm_num : (1:ℝ) < 2)]
  apply lintegral_congr
  intro x
  have hf := gaussianPDFReal_pos m v x hv
  have hg := gaussianPDFReal_pos 0 1 x one_ne_zero
  simp only [gaussianPDF, ratioIntegrand]
  rw [ENNReal.ofReal_rpow_of_pos hf, ENNReal.ofReal_rpow_of_pos hg,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hf.le _)]
  norm_num [Real.rpow_two, Real.rpow_neg_one, div_eq_mul_inv]

private lemma exp_ratio (A B z w : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    (A⁻¹ * Real.exp z)^2 / (B⁻¹ * Real.exp w) =
      (B/A^2) * Real.exp (z+z-w) := by
  rw [Real.exp_sub, Real.exp_add]
  field_simp [hA, hB, Real.exp_ne_zero w]

private lemma ratio_closed (m x : ℝ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) :
    ratioIntegrand m v x =
      (1 / (Real.sqrt (2*Real.pi) * (v:ℝ))) *
        Real.exp (x^2/2 - (x-m)^2/(v:ℝ)) := by
  have hπ : 0 < 2*Real.pi := by positivity
  have hπv : 0 < 2*Real.pi*(v:ℝ) := mul_pos hπ hv
  have hc :
      Real.sqrt (2*Real.pi) / (2*Real.pi*(v:ℝ)) =
        1 / (Real.sqrt (2*Real.pi) * (v:ℝ)) := by
    calc
      _ = Real.sqrt (2*Real.pi) / ((Real.sqrt (2*Real.pi))^2 * (v:ℝ)) := by
        rw [Real.sq_sqrt hπ.le]
      _ = _ := by
        field_simp [(Real.sqrt_pos.mpr hπ).ne', hv.ne']
  have he :
      -(x-m)^2/(2*(v:ℝ)) + -(x-m)^2/(2*(v:ℝ)) - (-x^2/2) =
        x^2/2 - (x-m)^2/(v:ℝ) := by
    field_simp [hv.ne']; ring
  simp only [ratioIntegrand, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [exp_ratio _ _ _ _ (Real.sqrt_pos.mpr hπv).ne' (Real.sqrt_pos.mpr hπ).ne',
    Real.sq_sqrt hπv.le, hc, he]

-- Below threshold the density quotient is a multiple of an actual normalized
-- Gaussian density: its variance is v/(2-v) and its mean is 2m/(2-v).
private lemma complete_square (m x : ℝ) {v w : ℝ≥0}
    (hv : 0 < (v : ℝ)) (hd : 0 < 2 - (v : ℝ))
    (hw : (w : ℝ) = (v : ℝ) / (2 - (v : ℝ))) :
    ratioIntegrand m v x =
      (Real.exp (m^2/(2-(v:ℝ))) / Real.sqrt ((v:ℝ)*(2-(v:ℝ)))) *
        gaussianPDFReal (2*m/(2-(v:ℝ))) w x := by
  let d : ℝ := 2-(v:ℝ)
  have hd' : 0 < d := hd
  have hn :
      Real.sqrt ((v:ℝ)*d) * Real.sqrt (2*Real.pi*((v:ℝ)/d)) =
        Real.sqrt (2*Real.pi) * (v:ℝ) := by
    calc
      _ = Real.sqrt (((v:ℝ)*d) * (2*Real.pi*((v:ℝ)/d))) :=
        (Real.sqrt_mul (mul_nonneg hv.le hd'.le) _).symm
      _ = Real.sqrt ((2*Real.pi)*(v:ℝ)^2) := by
        congr 1
        field_simp [hd'.ne']
      _ = _ := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi), Real.sqrt_sq hv.le]
  have hc :
      1/(Real.sqrt (2*Real.pi)*(v:ℝ)) =
        (Real.sqrt ((v:ℝ)*d))⁻¹ * (Real.sqrt (2*Real.pi*((v:ℝ)/d)))⁻¹ := by
    rw [← hn]
    simp [one_div, mul_comm]
  have he :
      x^2/2 - (x-m)^2/(v:ℝ) =
        m^2/d + (-(x-2*m/d)^2/(2*((v:ℝ)/d))) := by
    field_simp [hv.ne', hd'.ne']; dsimp only [d]; ring
  rw [ratio_closed m x hv, congrFun (gaussianPDFReal_def (2*m/(2-(v:ℝ))) w) x, hw]
  change (1/(Real.sqrt (2*Real.pi)*(v:ℝ))) *
      Real.exp (x^2/2-(x-m)^2/(v:ℝ)) =
    (Real.exp (m^2/d) / Real.sqrt ((v:ℝ)*d)) *
      ((Real.sqrt (2*Real.pi*((v:ℝ)/d)))⁻¹ *
        Real.exp (-(x-2*m/d)^2/(2*((v:ℝ)/d))))
  rw [hc, he, Real.exp_add]
  ring

private lemma infinite_on_ray {f : ℝ → ℝ} {A : Set ℝ} {c : ℝ}
    (hc : 0 < c) (hA : MeasurableSet A) (hinf : volume A = ⊤)
    (hlower : ∀ x ∈ A, c ≤ f x) :
    (∫⁻ x : ℝ, ENNReal.ofReal (f x)) = ⊤ := by
  apply top_unique
  calc
    (⊤ : ℝ≥0∞) = ∫⁻ _ : ℝ in A, ENNReal.ofReal c := by
      rw [setLIntegral_const, hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    _ ≤ ∫⁻ x : ℝ in A, ENNReal.ofReal (f x) :=
      setLIntegral_mono' hA fun x hx => ENNReal.ofReal_le_ofReal (hlower x hx)
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **Gaussian second likelihood moment and its variance threshold.**
Let $P=N(m,v)$ with positive variance $v$, and let $Q=N(0,1)$. The second
moment under $Q$ of $dP/dQ$, equivalently $1+\chi^2(P\Vert Q)$, is
$\exp(m^2/(2-v))/\sqrt{v(2-v)}$ for $v<2$ and is infinite for $v\ge2$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.7, (7.44), p. 134, states the piecewise Pearson divergence. The
order-two moment, which equals one plus that divergence, is proved here by integration.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_pearson_variance_threshold (m : ℝ) {v : ℝ≥0} (hv₀ : v ≠ 0) :
    renyiMoment (gaussianReal m v) (gaussianReal 0 1) 2 =
      if (v:ℝ) < 2 then
        ENNReal.ofReal (Real.exp (m^2/(2-(v:ℝ))) /
          Real.sqrt ((v:ℝ)*(2-(v:ℝ))))
      else ⊤ := by
  have hv : 0 < (v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv₀)
  rw [moment_as_density m hv₀]
  by_cases h : (v:ℝ) < 2
  · rw [ite_eq_left h]
    have hd := sub_pos.mpr h
    let w : ℝ≥0 := ⟨(v:ℝ)/(2-(v:ℝ)), (div_pos hv hd).le⟩
    have hw : (w:ℝ) = (v:ℝ)/(2-(v:ℝ)) := rfl
    have hw₀ : w ≠ 0 := by
      intro hz
      have hzero : (w:ℝ) = 0 := by rw [hz]; rfl
      exact (div_pos hv hd).ne' (hw.symm.trans hzero)
    let c : ℝ := Real.exp (m^2/(2-(v:ℝ))) / Real.sqrt ((v:ℝ)*(2-(v:ℝ)))
    have hc : 0 < c := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (mul_pos hv hd))
    calc
      _ = ∫⁻ x : ℝ, ENNReal.ofReal c * gaussianPDF (2*m/(2-(v:ℝ))) w x := by
        apply lintegral_congr
        intro x
        change ENNReal.ofReal (ratioIntegrand m v x) =
          ENNReal.ofReal c * ENNReal.ofReal (gaussianPDFReal (2*m/(2-(v:ℝ))) w x)
        rw [show ratioIntegrand m v x = c * gaussianPDFReal (2*m/(2-(v:ℝ))) w x
          from complete_square m x hv hd hw, ENNReal.ofReal_mul hc.le]
      _ = _ := by
        rw [lintegral_const_mul _ (measurable_gaussianPDF _ _),
          lintegral_gaussianPDF_eq_one _ hw₀, mul_one]
  · rw [ite_eq_right h]
    have hv₂ : 0 ≤ (v:ℝ)-2 := sub_nonneg.mpr (le_of_not_gt h)
    let c : ℝ := (1/(Real.sqrt (2*Real.pi)*(v:ℝ))) * Real.exp (-m^2/(v:ℝ))
    have hpref : 0 < 1/(Real.sqrt (2*Real.pi)*(v:ℝ)) := by positivity
    have hc : 0 < c := mul_pos hpref (Real.exp_pos _)
    have lower (x : ℝ) (hx : 0 ≤ m*x) : c ≤ ratioIntegrand m v x := by
      have hid : (x^2/2-(x-m)^2/(v:ℝ)) - (-m^2/(v:ℝ)) =
          (((v:ℝ)-2)*x^2 + 4*(m*x))/(2*(v:ℝ)) := by
        field_simp [hv.ne']; ring
      have hnon : 0 ≤ (((v:ℝ)-2)*x^2 + 4*(m*x))/(2*(v:ℝ)) :=
        div_nonneg (add_nonneg (mul_nonneg hv₂ (sq_nonneg x))
          (mul_nonneg (by norm_num) hx)) (mul_nonneg (by norm_num) hv.le)
      have he : -m^2/(v:ℝ) ≤ x^2/2-(x-m)^2/(v:ℝ) := by
        linarith only [hid, hnon]
      rw [ratio_closed m x hv]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hpref.le
    by_cases hm : 0 ≤ m
    · exact infinite_on_ray (A := Ioi (0:ℝ)) hc measurableSet_Ioi (Real.volume_Ioi)
        (fun x hx => lower x (mul_nonneg hm (le_of_lt hx)))
    · exact infinite_on_ray (A := Iio (0:ℝ)) hc measurableSet_Iio (Real.volume_Iio)
        (fun x hx => lower x (mul_nonneg_of_nonpos_of_nonpos
          (le_of_lt (lt_of_not_ge hm)) (le_of_lt hx)))

end
end InformationTheory
