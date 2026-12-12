/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.FractionalLinearComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The quadratic endpoint of the fractional-linear extinction bound

For a law supported on `{0, 1, 2}`, write `a = P(0)` and `b = P(2)`. If `0 < a < b`, the two
fixed points of its generating function are `1` and `a / b`. The gap above the matching
fractional-linear pgf factors as a square times `1 - x`. This supplies the `P(3) = 0` case of the
four-point criterion without evaluating the cubic threshold at its singular endpoint.
-/

public section

open MeasureTheory Set

namespace MathlibExt.Probability.GaltonWatson

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

private theorem pgf_quadratic {x : ℝ} (h₃ : ∀ k, 3 ≤ k → ν {k} = 0) (hx : |x| ≤ 1) :
    pgf id ν x = ν.real {0} + (1 - ν.real {0} - ν.real {2}) * x + ν.real {2} * x ^ 2 := by
  have poly (z : ℝ) (hz : |z| ≤ 1) :
      pgf id ν z = ν.real {0} + ν.real {1} * z + ν.real {2} * z ^ 2 := by
    rw [pgf_eq_tsum id ν measurable_id hz, tsum_eq_sum (s := Finset.range 3)]
    · simp only [id_eq, Set.ofPred_eq_eq_singleton, Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      simp [measureReal_def, h₃ k hk]
  have h := poly 1 (by norm_num)
  rw [pgf_one] at h
  rw [poly x hx]
  linear_combination -x * h

/-- For an offspring law supported on `{0, 1, 2}` with `0 < a = P(0) < b = P(2)`, the
ultimate extinction probability is `a / b` and the derivative of the pgf there is `1 + a - b`.

Sources: R. Bürger, *Bounds for survival probabilities in supercritical Galton–Watson processes
and applications to population genetics*, arXiv:2503.21403v2, Remark 4.13. -/
theorem extinctionProb_extinctionRate_of_quadratic (h₃ : ∀ k, 3 ≤ k → ν {k} = 0)
    (ha : 0 < ν.real {0}) (hab : ν.real {0} < ν.real {2}) :
    extinctionProb ν = ν.real {0} / ν.real {2} ∧
      extinctionRate ν = 1 + ν.real {0} - ν.real {2} := by
  set a := ν.real {0}
  set b := ν.real {2}
  have hb := ha.trans hab
  have hq0 := div_pos ha hb
  have hq1 := (div_lt_one hb).2 hab
  have hleast := isLeast_extinctionProb ν
  have hc : b * (a / b) = a := by field_simp
  have hfix (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : pgf id ν x - x = (1 - x) * (a - b * x) := by
    rw [pgf_quadratic h₃ (by rw [abs_of_nonneg hx.1]; exact hx.2)]
    dsimp only [a, b]
    ring
  have hle : extinctionProb ν ≤ a / b := by
    refine hleast.2 ⟨⟨hq0.le, hq1.le⟩, sub_eq_zero.mp ?_⟩
    rw [hfix _ ⟨hq0.le, hq1.le⟩, hc, sub_self, mul_zero]
  have he : (1 - extinctionProb ν) * (a - b * extinctionProb ν) = 0 := by
    rw [← hfix _ hleast.1.1, hleast.1.2, sub_self]
  have hm := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hle.trans_lt hq1).ne')
  have hq : extinctionProb ν = a / b := (eq_div_iff hb.ne').2 (by linarith)
  refine ⟨hq, ?_⟩
  have hpoly : HasDerivAt (fun x : ℝ => a + (1 - a - b) * x + b * x ^ 2)
      (1 + a - b) (a / b) := by
    convert ((((hasDerivAt_id (a / b)).const_mul (1 - a - b)).const_add a).add
      ((hasDerivAt_pow 2 (a / b)).const_mul b)) using 1
    · rfl
    · simp only [mul_one, Nat.cast_ofNat]
      nlinarith [hc]
  rw [extinctionRate, hq]
  apply HasDerivAt.deriv (hpoly.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (show -1 < a / b by linarith) hq1] with x hx
  exact pgf_quadratic h₃ (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)

/-- For an offspring law supported on `{0, 1, 2}` with `0 < a = P(0) < b = P(2)`, the pgf
minus its matched fractional-linear pgf at `x ∈ [0, 1]` is `(1 - x)(a - b x)² / (1 + a - b x)`.

Sources: R. Bürger, *Bounds for survival probabilities in supercritical Galton–Watson processes
and applications to population genetics*, arXiv:2503.21403v2, Remark 4.13. -/
theorem pgf_sub_fracLinearMatch_of_quadratic (h₃ : ∀ k, 3 ≤ k → ν {k} = 0)
    (ha : 0 < ν.real {0}) (hab : ν.real {0} < ν.real {2}) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    pgf id ν x - fracLinearMatch (extinctionProb ν) (extinctionRate ν) x =
      (1 - x) * (ν.real {0} - ν.real {2} * x) ^ 2 / (1 + ν.real {0} - ν.real {2} * x) := by
  obtain ⟨hq, hγ⟩ := extinctionProb_extinctionRate_of_quadratic h₃ ha hab
  rw [hq, hγ, pgf_quadratic h₃ (by rw [abs_of_nonneg hx.1]; exact hx.2)]
  set a := ν.real {0}
  set b := ν.real {2}
  have hb := ha.trans hab
  have hb1 : b ≤ 1 := measureReal_le_one
  have hbX : b * x ≤ 1 := (mul_le_of_le_one_right hb.le hx.2).trans hb1
  have hD : 0 < 1 + a - b * x := by linarith
  have hA : 0 < 1 + a := by linarith
  have hcoef : (1 - (1 + a - b)) / (1 - a / b * (1 + a - b)) = b / (1 + a) := by
    have hg : 0 ≤ 1 + a - b := by linarith
    have hg' : 1 + a - b < 1 := by linarith
    have hq1 := (div_lt_one hb).2 hab
    have h : 0 < 1 - a / b * (1 + a - b) := sub_pos.mpr
      ((mul_le_of_le_one_left hg hq1.le).trans_lt hg')
    rw [div_eq_div_iff h.ne' hA.ne']
    field_simp
    ring
  rw [fracLinearMatch, hcoef, fracLinear]
  have hd : 1 - x * (b / (1 + a)) = (1 + a - b * x) / (1 + a) := by field_simp
  rw [hd]
  field_simp
  ring

/-- For an offspring law on `{0, 1, 2, 3}` with `p₀ > 0` and `p₀ < p₂ + 2p₃` (mean above one),
the matched fractional-linear lower bound for extinction holds in every generation if and only if
`p₃ = 0` or `p₀ ≥ fracLinearThreshold p₂ p₃`. For `p₃ > 0` the threshold is
`1/2 - (p₂+p₃)(p₂+p₃+√(8p₃+(p₂+p₃)²))/(8p₃)`; no threshold is needed when `p₃ = 0`.

Sources: R. Bürger, *Bounds for survival probabilities in supercritical Galton–Watson processes
and applications to population genetics*, arXiv:2503.21403v2, Eq. (4.37), Corollary 4.12(1)
and Remark 4.13. The positive-cubic criterion used here includes the boundary `p₁ = 0`. -/
theorem law_real_zero_lower_bound_iff_of_atMostThree (h₄ : ∀ k, 4 ≤ k → ν {k} = 0)
    (ha : 0 < ν.real {0}) (hm : ν.real {0} < ν.real {2} + 2 * ν.real {3}) :
    (∀ n : ℕ, extinctionProb ν * (1 - extinctionRate ν ^ n) /
      (1 - extinctionRate ν ^ n * extinctionProb ν) ≤ (law ν n).real {0}) ↔
        ν.real {3} = 0 ∨ fracLinearThreshold (ν.real {2}) (ν.real {3}) ≤ ν.real {0} := by
  by_cases h : ν.real {3} = 0
  · simp only [h, true_or, iff_true]
    have h₃ (k : ℕ) (hk : 3 ≤ k) : ν {k} = 0 := by
      rcases hk.eq_or_lt with rfl | hk
      · simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top] using h
      · exact h₄ _ hk
    rw [h, mul_zero, add_zero] at hm
    have hb := ha.trans hm
    have hq := (extinctionProb_extinctionRate_of_quadratic h₃ ha hm).1
    have hq0 : 0 < extinctionProb ν := hq ▸ div_pos ha hb
    have hq1 : extinctionProb ν < 1 := hq ▸ (div_lt_one hb).2 hm
    intro n
    refine (law_real_zero_mem_Icc_of_fracLinearMatch_le hq0 hq1 (fun x hx => ?_) n).1.1
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hq1.le⟩
    apply sub_nonneg.mp
    rw [pgf_sub_fracLinearMatch_of_quadratic h₃ ha hm hx']
    have hbx := (mul_le_of_le_one_right hb.le hx'.2).trans (measureReal_le_one (μ := ν))
    exact div_nonneg (mul_nonneg (sub_nonneg.2 hx'.2) (sq_nonneg _)) (by linarith)
  · have hpos : 0 < ν.real {3} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
    simpa only [h, false_or] using (fracLinearMatch_le_iff_of_support_subset h₄ ha hpos hm).1

end MathlibExt.Probability.GaltonWatson
