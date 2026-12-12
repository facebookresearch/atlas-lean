/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Trade.FrechetFrontier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Tactic

/-!
# Tests for the convergence of the frontier of knowledge to a Fréchet distribution

Fréchet frontiers fed by a source distribution concentrated at `1`: with `θ = β = 1`, the arrival
rate `α_t = e^t`, the source distribution `G_t = δ_1` and the frontier `F_t(q) = e^{-e^t/q}` on
`(0, ∞)`, the frontier evolves by `d/dt ln F_t(q) = -e^t/q = -∫_0^∞ α_t (q/q')^{-1} dG_t(q')`,
the stock of knowledge is `λ_t = ∫_{-∞}^t e^τ dτ = e^t`, and the theorem applies:
`F_t(λ_t q) = e^{-1/q}` for every `t`.
-/

namespace DomainsTest.Economics.FrechetFrontier

open Domains.Economics.FrechetFrontier MeasureTheory Filter Topology Set
open scoped ENNReal

-- The Fréchet distribution function `q ↦ e^{-c/q}` on `(0, ∞)`, and `0` elsewhere.
noncomputable def frechetCdf (c q : ℝ) : ℝ := if 0 < q then Real.exp (-(c * q⁻¹)) else 0

theorem frechetCdf_of_pos (c : ℝ) {q : ℝ} (hq : 0 < q) :
    frechetCdf c q = Real.exp (-(c * q⁻¹)) := by
  simp only [frechetCdf, hq, ↓reduceIte]

theorem frechetCdf_of_nonpos (c : ℝ) {q : ℝ} (hq : q ≤ 0) : frechetCdf c q = 0 := by
  simp only [frechetCdf, not_lt.2 hq, ↓reduceIte]

theorem monotone_frechetCdf {c : ℝ} (hc : 0 < c) : Monotone (frechetCdf c) := by
  intro x y hxy
  rcases le_or_gt x 0 with hx | hx
  · rw [frechetCdf_of_nonpos c hx]
    rcases le_or_gt y 0 with hy | hy
    · rw [frechetCdf_of_nonpos c hy]
    · rw [frechetCdf_of_pos c hy]
      exact (Real.exp_pos _).le
  · rw [frechetCdf_of_pos c hx, frechetCdf_of_pos c (hx.trans_le hxy)]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (inv_anti₀ hx hxy) hc.le))

theorem continuousWithinAt_frechetCdf {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ContinuousWithinAt (frechetCdf c) (Ici x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] frechetCdf c := by
      filter_upwards [gt_mem_nhds hx] with q hq
      rw [frechetCdf_of_nonpos c hq.le]
    exact (continuousAt_const.congr h).continuousWithinAt
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, frechetCdf_of_nonpos c le_rfl]
    have h : Tendsto (fun q : ℝ => Real.exp (-(c * q⁻¹))) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hc))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [frechetCdf_of_pos c hq]
  · have h : ContinuousAt (fun q : ℝ => Real.exp (-(c * q⁻¹))) x :=
      Real.continuous_exp.continuousAt.comp
        ((continuousAt_const.mul (continuousAt_inv₀ hx.ne')).neg)
    refine (h.congr ?_).continuousWithinAt
    filter_upwards [lt_mem_nhds hx] with q hq
    rw [frechetCdf_of_pos c hq]

-- The Stieltjes function of the Fréchet distribution `e^{-c/q}`.
noncomputable def frechet {c : ℝ} (hc : 0 < c) : StieltjesFunction ℝ where
  toFun := frechetCdf c
  mono' := monotone_frechetCdf hc
  right_continuous' := continuousWithinAt_frechetCdf hc

theorem tendsto_frechet_atBot {c : ℝ} (hc : 0 < c) : Tendsto (frechet hc) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot 0] with q hq
  exact (frechetCdf_of_nonpos c hq).symm

theorem tendsto_frechet_atTop {c : ℝ} (hc : 0 < c) : Tendsto (frechet hc) atTop (𝓝 1) := by
  have h : Tendsto (fun q : ℝ => Real.exp (-(c * q⁻¹))) atTop (𝓝 1) := by
    have := ((tendsto_inv_atTop_zero.const_mul c).neg).rexp
    simpa only [mul_zero, neg_zero, Real.exp_zero] using this
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact (frechetCdf_of_pos c hq).symm

theorem frechet_measure_Iic {c : ℝ} (hc : 0 < c) (q : ℝ) :
    (frechet hc).measure (Iic q) = ENNReal.ofReal (frechetCdf c q) := by
  rw [StieltjesFunction.measure_Iic _ (tendsto_frechet_atBot hc), sub_zero]
  rfl

theorem isProbabilityMeasure_frechet {c : ℝ} (hc : 0 < c) :
    IsProbabilityMeasure (frechet hc).measure :=
  ⟨by rw [StieltjesFunction.measure_univ _ (tendsto_frechet_atBot hc) (tendsto_frechet_atTop hc),
    sub_zero, ENNReal.ofReal_one]⟩

/-! ### The example -/

-- The frontier `F_t(q) = e^{-e^t/q}`, the source distribution `δ_1` and the arrival rate `e^t`.
noncomputable def frontier (t : ℝ) : Measure ℝ := (frechet (Real.exp_pos t)).measure

noncomputable def source (_ : ℝ) : Measure ℝ := Measure.dirac 1

theorem frontier_Iic (t q : ℝ) : (frontier t (Iic q)).toReal = frechetCdf (Real.exp t) q := by
  rw [frontier, frechet_measure_Iic, ENNReal.toReal_ofReal]
  rcases le_or_gt q 0 with hq | hq
  · rw [frechetCdf_of_nonpos _ hq]
  · rw [frechetCdf_of_pos _ hq]
    exact (Real.exp_pos _).le

-- The `βθ` moment of `δ_1` is `1`.
theorem moment_source (t : ℝ) : ∫ x in Ioi 0, x ^ ((1 : ℝ) * 1) ∂(source t) = 1 := by
  simp [source, setIntegral_dirac]

-- The stock of knowledge is `e^t`.
theorem knowledgeStock_eq (t : ℝ) :
    knowledgeStock Real.exp source 1 1 t = ENNReal.ofReal (Real.exp t) := by
  simp_rw [knowledgeStock, moment_source, mul_one]
  rw [← integral_exp_Iic t, ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Iic t)
    (ae_of_all _ fun τ => (Real.exp_pos τ).le)]

theorem hasDerivAt_log_frontier (t : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun s => Real.log (frontier s (Iic q)).toReal)
      (-∫ q' in Ioi 0, Real.exp t * (q / q' ^ (1 : ℝ)) ^ (-(1 : ℝ)) ∂(source t)) t := by
  have hfun : (fun s => Real.log (frontier s (Iic q)).toReal) =
      fun s => -(Real.exp s * q⁻¹) := by
    funext s
    rw [frontier_Iic, frechetCdf_of_pos _ hq, Real.log_exp]
  simp only [hfun, source, setIntegral_dirac, mem_Ioi, zero_lt_one, ↓reduceIte, Real.one_rpow,
    div_one, Real.rpow_neg_one]
  exact ((Real.hasDerivAt_exp t).mul_const q⁻¹).neg

theorem tendsto_tail (t : ℝ) : Tendsto (fun q : ℝ => q ^ ((1 : ℝ) * 1) *
    (1 - (source t (Iic q)).toReal)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  rw [source, Measure.dirac_apply_of_mem (mem_Iic.2 hq)]
  simp

-- The theorem applies: both claims hold for the example.
theorem frechet_example :
    (∀ t q, 0 < q → HasDerivAt (fun s => Real.log (frontier s (Iic q)).toReal)
      (-(Real.exp t * q ^ (-(1 : ℝ)) * ∫ x in Ioi 0, x ^ ((1 : ℝ) * 1) ∂(source t))) t) ∧
    ∀ q, 0 < q → Tendsto (fun t =>
      (frontier t (Iic ((knowledgeStock Real.exp source 1 1 t).toReal ^ (1 / (1 : ℝ)) * q))).toReal)
        atTop (𝓝 (Real.exp (-q ^ (-(1 : ℝ))))) := by
  have key := hasDerivAt_log_frontier_and_tendsto (θ := 1) (β := 1) (F := frontier)
    (G := source) (α := Real.exp) one_pos
    (fun t => isProbabilityMeasure_frechet (Real.exp_pos t))
    (fun t => by rw [frontier, frechet_measure_Iic, frechetCdf_of_nonpos _ le_rfl,
      ENNReal.ofReal_zero])
    (fun t q hq => by rw [frontier_Iic, frechetCdf_of_pos _ hq]; exact Real.exp_pos _)
    (fun t => ⟨by rw [source]; infer_instance,
      by simp [source]⟩)
    Real.exp_pos
    (fun t => by
      by_contra h
      have h1 := moment_source t
      rw [integral_undef h] at h1
      exact zero_ne_one h1)
    (fun t q hq => hasDerivAt_log_frontier t hq) tendsto_tail
  refine ⟨key.1, key.2 (fun t => by rw [knowledgeStock_eq]; exact ENNReal.ofReal_ne_top) ?_⟩
  simp only [knowledgeStock_eq, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact Real.tendsto_exp_atTop

-- In the example, the rescaled frontier is already Fréchet: `F_t(e^t q) = e^{-1/q}`.
theorem frontier_rescaled (t : ℝ) {q : ℝ} (hq : 0 < q) :
    (frontier t (Iic (Real.exp t * q))).toReal = Real.exp (-q ^ (-(1 : ℝ))) := by
  rw [frontier_Iic, frechetCdf_of_pos _ (mul_pos (Real.exp_pos t) hq), Real.rpow_neg_one,
    mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos t).ne', one_mul]

end DomainsTest.Economics.FrechetFrontier
