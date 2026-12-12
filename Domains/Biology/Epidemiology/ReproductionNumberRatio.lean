/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.EulerLotka
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Reproduction-number ratio from a growth-rate difference

A resident variant and a new variant grow exponentially at rates `r₁` and
`r₂ = r₁ + Δr` with the same generation-interval distribution `g`. The
multiplicative transmission advantage `R₂ / R₁`, in general and for fixed and
gamma generation intervals, with the small-growth-rate approximation.

## Main results

* `Domains.Biology.ReproductionNumberRatio.reproductionNumber_ratio`:
  the general moment-generating-function identity, the fixed-interval closed
  form, the three gamma closed forms, the big-`O` approximation of the gamma
  exponent, and the dependence of the gamma ratio on `r₁`.

## References

* N. G. Davies, S. Abbott, R. C. Barnard, et al., "Estimated
  transmissibility and impact of SARS-CoV-2 lineage B.1.1.7 in England", Science
  372 (2021) eabg3055, "Measuring the new variant's growth rate" and Materials and methods,
  "Competitive advantage and increased growth rate", https://doi.org/10.1126/science.abg3055;
  J. Wallinga,
  M. Lipsitch, "How generation intervals shape the relationship between growth
  rates and reproductive numbers", Proc. R. Soc. B 274 (2007) 599–604,
  https://doi.org/10.1098/rspb.2006.3754.
-/

@[expose] public section

namespace Domains.Biology.ReproductionNumberRatio

open MeasureTheory ProbabilityTheory Asymptotics
open MathlibExt.Biology.Epidemiology.EulerLotka
open scoped Topology

set_option linter.unusedVariables false in
/-- **Reproduction-number ratio from a growth-rate difference.** Let a resident
variant and a new variant grow exponentially at rates `r₁` and `r₂ = r₁ + Δr`,
sharing the same generation-interval distribution `g`, any probability distribution on the
real line whose moment generating function `M_g` is finite at `-r₁` and `-r₂`. By the
Euler–Lotka relation each reproduction number is `Rᵥ = 1 / M_g(-rᵥ)`, so the multiplicative
transmission advantage is `R₂ / R₁ = M_g(-r₁) / M_g(-r₂)`. For a fixed generation
interval `g = δ_T`, `T` any real number, this is `e ^ (Δr * T)`, independent of `r₁`. For
a gamma generation interval with shape `α > 0` and rate `β > 0` (mean
`T = α / β`), with `r₁, r₂ > -β`, the ratio is
`((1 + r₂ / β) / (1 + r₁ / β)) ^ α = exp (α * log ((β + r₂) / (β + r₁)))
= (1 + Δr / (β + r₁)) ^ α`, and the exponent satisfies
`α * log ((β + r₂) / (β + r₁)) - Δr * T = O (|Δr * T| * (|r₁| + |Δr|) / β)`
as `(r₁, Δr) → 0`, so the fixed-interval formula is a good approximation when
growth rates are small compared with `β`. For fixed `Δr ≠ 0` the gamma ratio
takes distinct values as `r₁` varies over its domain.

Sources: N. G. Davies, S. Abbott, R. C. Barnard, et al., "Estimated
transmissibility and impact of SARS-CoV-2 lineage B.1.1.7 in England", Science
372 (2021) eabg3055, "Measuring the new variant's growth rate" and Materials and methods,
"Competitive advantage and increased growth rate", https://doi.org/10.1126/science.abg3055;
J. Wallinga,
M. Lipsitch, "How generation intervals shape the relationship between growth
rates and reproductive numbers", Proc. R. Soc. B 274 (2007) 599–604,
https://doi.org/10.1098/rspb.2006.3754. -/
public theorem reproductionNumber_ratio :
    (∀ (g : Measure ℝ) [IsProbabilityMeasure g] (r₁ Δr : ℝ)
      (h₁ : Integrable (fun a => Real.exp (-r₁ * a)) g)
      (h₂ : Integrable (fun a => Real.exp (-(r₁ + Δr) * a)) g),
      reproductionNumber g (r₁ + Δr) / reproductionNumber g r₁
        = mgf id g (-r₁) / mgf id g (-(r₁ + Δr)))
    ∧ (∀ (T r₁ Δr : ℝ),
      reproductionNumber (Measure.dirac T) (r₁ + Δr)
          / reproductionNumber (Measure.dirac T) r₁
        = Real.exp (Δr * T))
    ∧ (∀ (α β r₁ Δr : ℝ) (hα : 0 < α) (hβ : 0 < β) (hr₁ : -β < r₁)
      (hr₂ : -β < r₁ + Δr),
      reproductionNumber (gammaMeasure α β) (r₁ + Δr)
          / reproductionNumber (gammaMeasure α β) r₁
        = ((1 + (r₁ + Δr) / β) / (1 + r₁ / β)) ^ α
      ∧ reproductionNumber (gammaMeasure α β) (r₁ + Δr)
          / reproductionNumber (gammaMeasure α β) r₁
        = Real.exp (α * Real.log ((β + (r₁ + Δr)) / (β + r₁)))
      ∧ reproductionNumber (gammaMeasure α β) (r₁ + Δr)
          / reproductionNumber (gammaMeasure α β) r₁
        = (1 + Δr / (β + r₁)) ^ α)
    ∧ (∀ (α β : ℝ) (hα : 0 < α) (hβ : 0 < β),
      (fun p : ℝ × ℝ => α * Real.log ((β + (p.1 + p.2)) / (β + p.1))
        - p.2 * (α / β))
        =O[𝓝 (0, 0)] fun p : ℝ × ℝ => |p.2 * (α / β)| * ((|p.1| + |p.2|) / β))
    ∧ (∀ (α β Δr : ℝ) (hα : 0 < α) (hβ : 0 < β) (hΔ : Δr ≠ 0),
      ∃ (r₁ r₁' : ℝ), -β < r₁ ∧ -β < r₁ + Δr ∧ -β < r₁' ∧ -β < r₁' + Δr
        ∧ reproductionNumber (gammaMeasure α β) (r₁ + Δr)
            / reproductionNumber (gammaMeasure α β) r₁
          ≠ reproductionNumber (gammaMeasure α β) (r₁' + Δr)
            / reproductionNumber (gammaMeasure α β) r₁')
    := by
  have hgen : ∀ (g : Measure ℝ) [IsProbabilityMeasure g] (r₁ Δr : ℝ)
      (h₁ : Integrable (fun a => Real.exp (-r₁ * a)) g)
      (h₂ : Integrable (fun a => Real.exp (-(r₁ + Δr) * a)) g),
      reproductionNumber g (r₁ + Δr) / reproductionNumber g r₁
        = mgf id g (-r₁) / mgf id g (-(r₁ + Δr)) := by
    intro g _ r₁ Δr _ _
    simp only [reproductionNumber, inv_div_inv]
  have hdirac : ∀ (T r₁ Δr : ℝ),
      reproductionNumber (Measure.dirac T) (r₁ + Δr)
          / reproductionNumber (Measure.dirac T) r₁
        = Real.exp (Δr * T) := by
    intro T r₁ Δr
    rw [reproductionNumber_dirac, reproductionNumber_dirac,
      div_eq_iff (Real.exp_ne_zero _)]
    have h : (r₁ + Δr) * T = Δr * T + r₁ * T := by ring
    rw [h, Real.exp_add]
  have hgamma : ∀ (α β r₁ Δr : ℝ) (hα : 0 < α) (hβ : 0 < β) (hr₁ : -β < r₁)
      (hr₂ : -β < r₁ + Δr),
      reproductionNumber (gammaMeasure α β) (r₁ + Δr)
          / reproductionNumber (gammaMeasure α β) r₁
        = ((1 + (r₁ + Δr) / β) / (1 + r₁ / β)) ^ α
      ∧ reproductionNumber (gammaMeasure α β) (r₁ + Δr)
          / reproductionNumber (gammaMeasure α β) r₁
        = Real.exp (α * Real.log ((β + (r₁ + Δr)) / (β + r₁)))
      ∧ reproductionNumber (gammaMeasure α β) (r₁ + Δr)
          / reproductionNumber (gammaMeasure α β) r₁
        = (1 + Δr / (β + r₁)) ^ α := by
    intro α β r₁ Δr hα hβ hr₁ hr₂
    have hβ0 : β ≠ 0 := ne_of_gt hβ
    have h1 : (0:ℝ) < 1 + r₁ / β := by
      have h10 : (-1:ℝ) < r₁ / β := by
        rw [lt_div_iff₀ hβ]
        linarith
      linarith
    have h2 : (0:ℝ) < 1 + (r₁ + Δr) / β := by
      have h20 : (-1:ℝ) < (r₁ + Δr) / β := by
        rw [lt_div_iff₀ hβ]
        linarith
      linarith
    have h1ne : (1:ℝ) + r₁ / β ≠ 0 := ne_of_gt h1
    have hbr₁ : (0:ℝ) < β + r₁ := by linarith
    have hbr₂ : (0:ℝ) < β + (r₁ + Δr) := by linarith
    have hbr₁ne : β + r₁ ≠ 0 := ne_of_gt hbr₁
    have e1 : reproductionNumber (gammaMeasure α β) (r₁ + Δr)
          / reproductionNumber (gammaMeasure α β) r₁
        = ((1 + (r₁ + Δr) / β) / (1 + r₁ / β)) ^ α := by
      rw [reproductionNumber_gammaMeasure hα hβ hr₂,
        reproductionNumber_gammaMeasure hα hβ hr₁, ← Real.div_rpow h2.le h1.le]
    have hfrac : (1 + (r₁ + Δr) / β) / (1 + r₁ / β)
        = (β + (r₁ + Δr)) / (β + r₁) := by
      field_simp
    have hx : (0:ℝ) < (β + (r₁ + Δr)) / (β + r₁) := div_pos hbr₂ hbr₁
    refine ⟨e1, ?_, ?_⟩
    · rw [e1, hfrac, Real.rpow_def_of_pos hx α]
      congr 1
      ring
    · rw [e1]
      congr 1
      field_simp
      ring
  have hbigO : ∀ (α β : ℝ) (hα : 0 < α) (hβ : 0 < β),
      (fun p : ℝ × ℝ => α * Real.log ((β + (p.1 + p.2)) / (β + p.1))
        - p.2 * (α / β))
        =O[𝓝 (0, 0)] fun p : ℝ × ℝ => |p.2 * (α / β)| * ((|p.1| + |p.2|) / β) := by
    intro α β hα hβ
    rw [Asymptotics.isBigO_iff]
    refine ⟨10, ?_⟩
    have hball := Metric.ball_mem_nhds ((0, 0) : ℝ × ℝ)
      (show (0:ℝ) < β / 4 by linarith)
    filter_upwards [hball] with p hp
    rw [Metric.mem_ball] at hp
    simp only [Real.norm_eq_abs]
    have hfst : ((0, 0) : ℝ × ℝ).1 = 0 := rfl
    have hsnd : ((0, 0) : ℝ × ℝ).2 = 0 := rfl
    have hp1 : |p.1| < β / 4 := by
      have h1 : dist p.1 ((0, 0) : ℝ × ℝ).1 ≤ dist p (0, 0) := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      rw [Real.dist_eq, hfst, sub_zero] at h1
      exact lt_of_le_of_lt h1 hp
    have hp2 : |p.2| < β / 4 := by
      have h2 : dist p.2 ((0, 0) : ℝ × ℝ).2 ≤ dist p (0, 0) := by
        rw [Prod.dist_eq]
        exact le_max_right _ _
      rw [Real.dist_eq, hsnd, sub_zero] at h2
      exact lt_of_le_of_lt h2 hp
    have hp1' : -(β / 4) < p.1 := neg_lt_of_abs_lt hp1
    have hp2' : -(β / 4) < p.2 := neg_lt_of_abs_lt hp2
    have hB : (0:ℝ) < β + p.1 := by linarith
    have hBne : β + p.1 ≠ 0 := ne_of_gt hB
    have hβne : β ≠ 0 := ne_of_gt hβ
    have hd0 : (0:ℝ) ≤ |p.2| := abs_nonneg _
    have hr0 : (0:ℝ) ≤ |p.1| := abs_nonneg _
    have hsum0 : (0:ℝ) ≤ |p.1| + |p.2| := add_nonneg hr0 hd0
    have hG : |p.2 * (α / β)| * ((|p.1| + |p.2|) / β)
        = |p.2| * (α / β) * ((|p.1| + |p.2|) / β) := by
      rw [abs_mul, abs_of_pos (div_pos hα hβ)]
    have hGnonneg : (0:ℝ) ≤ |p.2 * (α / β)| * ((|p.1| + |p.2|) / β) := by
      exact mul_nonneg (abs_nonneg _)
        (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hβ.le)
    rw [abs_of_nonneg hGnonneg]
    have hfrac : (β + (p.1 + p.2)) / (β + p.1) = 1 + p.2 / (β + p.1) := by
      field_simp
      ring
    have hu_abs : |p.2 / (β + p.1)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hB, div_le_iff₀ hB]
      have hp2_le : |p.2| ≤ β / 4 := le_of_lt hp2
      linarith
    have hx_lt1 : |-(p.2 / (β + p.1))| < 1 := by
      rw [abs_neg]
      linarith [hu_abs]
    have hmath := Real.abs_log_sub_add_sum_range_le hx_lt1 1
    simp only [Finset.sum_range_one] at hmath
    norm_num at hmath
    have hleft : -(p.2 / (β + p.1)) + Real.log (1 + p.2 / (β + p.1))
        = Real.log (1 + p.2 / (β + p.1)) - p.2 / (β + p.1) := by ring
    rw [hleft] at hmath
    have h1m : (0:ℝ) < 1 - |p.2 / (β + p.1)| := by linarith [hu_abs]
    have hbound : (p.2 / (β + p.1)) ^ 2 / (1 - |p.2 / (β + p.1)|)
        ≤ 2 * (p.2 / (β + p.1)) ^ 2 := by
      rw [div_le_iff₀ h1m]
      nlinarith [hu_abs, sq_nonneg (p.2 / (β + p.1)),
        abs_nonneg (p.2 / (β + p.1))]
    have hlog : |Real.log (1 + p.2 / (β + p.1)) - p.2 / (β + p.1)|
        ≤ 2 * (p.2 / (β + p.1)) ^ 2 :=
      le_trans hmath hbound
    have hsplit : α * Real.log ((β + (p.1 + p.2)) / (β + p.1)) - p.2 * (α / β)
        = α * (Real.log (1 + p.2 / (β + p.1)) - p.2 / (β + p.1))
          + (α * (p.2 / (β + p.1)) - p.2 * (α / β)) := by
      rw [hfrac]
      ring
    have hgap2 : 9 * β ^ 2 / 16 ≤ (β + p.1) ^ 2 := by
      have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 3 * β / 4 by linarith)
        (show 3 * β / 4 ≤ β + p.1 by linarith) 2
      have e : (3 * β / 4) ^ 2 = 9 * β ^ 2 / 16 := by ring
      linarith
    have hgap2' : (0:ℝ) ≤ (β + p.1) ^ 2 - 9 * β ^ 2 / 16 := by linarith
    have hBgap : (0:ℝ) ≤ (β + p.1) - 3 * β / 4 := by linarith
    have hβ2pos : (0:ℝ) < β ^ 2 := pow_pos hβ 2
    have hB2pos : (0:ℝ) < (β + p.1) ^ 2 := pow_pos hB 2
    have hA : |α * (Real.log (1 + p.2 / (β + p.1)) - p.2 / (β + p.1))|
        ≤ 8 * (|p.2 * (α / β)| * ((|p.1| + |p.2|) / β)) := by
      have hA1 : |α * (Real.log (1 + p.2 / (β + p.1)) - p.2 / (β + p.1))|
          = α * |Real.log (1 + p.2 / (β + p.1)) - p.2 / (β + p.1)| := by
        rw [abs_mul, abs_of_pos hα]
      rw [hA1]
      refine le_trans (mul_le_mul_of_nonneg_left hlog hα.le) ?_
      rw [hG]
      have e1 : α * (2 * (p.2 / (β + p.1)) ^ 2)
          = 2 * α * p.2 ^ 2 / (β + p.1) ^ 2 := by
        rw [div_pow]
        ring
      have e2 : 8 * (|p.2| * (α / β) * ((|p.1| + |p.2|) / β))
          = 8 * |p.2| * α * (|p.1| + |p.2|) / β ^ 2 := by
        field_simp
      rw [e1, e2, div_le_iff₀ hB2pos, div_mul_eq_mul_div, le_div_iff₀ hβ2pos,
        ← sq_abs p.2]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hα.le hd0) hsum0) hgap2',
        mul_nonneg (mul_nonneg (mul_nonneg hα.le (sq_nonneg β)) hd0) hr0,
        mul_nonneg (mul_nonneg (mul_nonneg hα.le (sq_nonneg β)) hd0) hd0]
    have hBnd : |α * (p.2 / (β + p.1)) - p.2 * (α / β)|
        ≤ 2 * (|p.2 * (α / β)| * ((|p.1| + |p.2|) / β)) := by
      have e : α * (p.2 / (β + p.1)) - p.2 * (α / β)
          = -(α * p.2 * p.1 / (β * (β + p.1))) := by
        field_simp
        ring
      have eabs : |α * p.2 * p.1 / (β * (β + p.1))|
          = α * |p.2| * |p.1| / (β * (β + p.1)) := by
        simp only [abs_div, abs_mul, abs_of_pos hα, abs_of_pos hβ, abs_of_pos hB]
      have e3 : 2 * (|p.2| * (α / β) * ((|p.1| + |p.2|) / β))
          = 2 * |p.2| * α * (|p.1| + |p.2|) / β ^ 2 := by
        field_simp
      have hβBpos : (0:ℝ) < β * (β + p.1) := mul_pos hβ hB
      rw [e, abs_neg, eabs, hG, e3, div_le_iff₀ hβBpos, div_mul_eq_mul_div,
        le_div_iff₀ hβ2pos]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα.le hβ.le)
        hd0) hsum0) hBgap,
        mul_nonneg (mul_nonneg (mul_nonneg hα.le (sq_nonneg β)) hd0) hr0,
        mul_nonneg (mul_nonneg (mul_nonneg hα.le (sq_nonneg β)) hd0) hd0]
    rw [hsplit]
    refine le_trans (abs_add_le _ _) ?_
    linarith [hA, hBnd]
  have hdistinct : ∀ (α β Δr : ℝ) (hα : 0 < α) (hβ : 0 < β) (hΔ : Δr ≠ 0),
      ∃ (r₁ r₁' : ℝ), -β < r₁ ∧ -β < r₁ + Δr ∧ -β < r₁' ∧ -β < r₁' + Δr
        ∧ reproductionNumber (gammaMeasure α β) (r₁ + Δr)
            / reproductionNumber (gammaMeasure α β) r₁
          ≠ reproductionNumber (gammaMeasure α β) (r₁' + Δr)
            / reproductionNumber (gammaMeasure α β) r₁' := by
    intro α β Δr hα hβ hΔ
    have d1 : -β < |Δr| := lt_of_lt_of_le (neg_lt_zero.mpr hβ) (abs_nonneg _)
    have d2 : -β < |Δr| + Δr := by
      have h0 : (0:ℝ) ≤ |Δr| + Δr := by linarith [neg_abs_le Δr]
      exact lt_of_lt_of_le (neg_lt_zero.mpr hβ) h0
    have d3 : -β < |Δr| + 1 := by
      have h0 : (0:ℝ) ≤ |Δr| + 1 := by linarith [abs_nonneg Δr]
      exact lt_of_lt_of_le (neg_lt_zero.mpr hβ) h0
    have d4 : -β < |Δr| + 1 + Δr := by
      have h0 : (0:ℝ) ≤ |Δr| + 1 + Δr := by linarith [neg_abs_le Δr]
      exact lt_of_lt_of_le (neg_lt_zero.mpr hβ) h0
    refine ⟨|Δr|, |Δr| + 1, d1, d2, d3, d4, ?_⟩
    have e1 := (hgamma α β |Δr| Δr hα hβ d1 d2).2.2
    have e2 := (hgamma α β (|Δr| + 1) Δr hα hβ d3 d4).2.2
    rw [e1, e2]
    have hD1 : (0:ℝ) < β + |Δr| := by linarith [abs_nonneg Δr]
    have hD2 : (0:ℝ) < β + (|Δr| + 1) := by linarith [abs_nonneg Δr]
    have hb1 : (0:ℝ) < 1 + Δr / (β + |Δr|) := by
      have h : (-1:ℝ) < Δr / (β + |Δr|) := by
        rw [lt_div_iff₀ hD1]
        linarith [neg_abs_le Δr]
      linarith
    have hb2 : (0:ℝ) < 1 + Δr / (β + (|Δr| + 1)) := by
      have h : (-1:ℝ) < Δr / (β + (|Δr| + 1)) := by
        rw [lt_div_iff₀ hD2]
        linarith [neg_abs_le Δr]
      linarith
    have hden : β + |Δr| ≠ β + (|Δr| + 1) := by
      have hlt : β + |Δr| < β + (|Δr| + 1) := by linarith
      exact ne_of_lt hlt
    have hbase : 1 + Δr / (β + |Δr|) ≠ 1 + Δr / (β + (|Δr| + 1)) := by
      intro hcon
      have heq : Δr / (β + |Δr|) = Δr / (β + (|Δr| + 1)) := by linarith
      have hD1ne : β + |Δr| ≠ 0 := ne_of_gt hD1
      have hD2ne : β + (|Δr| + 1) ≠ 0 := ne_of_gt hD2
      field_simp at heq
      exact hden heq.symm
    rcases lt_or_gt_of_ne hbase with hlt | hgt
    · exact ne_of_lt (Real.rpow_lt_rpow hb1.le hlt hα)
    · exact ne_of_gt (Real.rpow_lt_rpow hb2.le hgt hα)
  exact ⟨hgen, hdirac, hgamma, hbigO, hdistinct⟩

end Domains.Biology.ReproductionNumberRatio
