/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Classical.IntrogressedAncestryDecay
import Mathlib.Probability.Distributions.Exponential

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open Domains.Biology.PopulationGenetics.Classical.IntrogressedAncestryDecay

-- With `rL > 0`, the coordinate of `expMeasure (r * L)`, read as a time in `[0, ∞]`, has the
-- survival function the theorem asks for.
private theorem survival_expMeasure {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (ht : 0 ≤ t) :
    (expMeasure ρ).real {x : ℝ | ENNReal.ofReal t < ENNReal.ofReal x} = Real.exp (-(ρ * t)) := by
  have := isProbabilityMeasure_expMeasure hρ
  have hset : {x : ℝ | ENNReal.ofReal t < ENNReal.ofReal x} = Ioi t := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioi, ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨fun h => h.1, fun h => ⟨h, ht.trans_lt h⟩⟩
  rw [hset, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq hρ, ite_eq_left ht]
  ring

-- Non-vacuity for `rL > 0`: the theorem applies to an exponential breaking time. With
-- `rL = s = 1` and `T = log 2`, the expectation is `f₀ * (1 + 1 / 4) / 2 = 5 f₀ / 8`.
example (f₀ : ℝ) :
    ∫ x, f₀ * Real.exp (-(1 * (min (ENNReal.ofReal x) (ENNReal.ofReal (Real.log 2))).toReal))
        ∂(expMeasure (1 * 1)) = 5 / 8 * f₀ := by
  have hρ : (0 : ℝ) < 1 * 1 := by norm_num
  have := isProbabilityMeasure_expMeasure hρ
  have h := expected_frequency (expMeasure (1 * 1)) (r := 1) (L := 1) one_pos f₀
    ENNReal.measurable_ofReal (survival_expMeasure hρ)
  simp only at h
  rw [(h.1 _ (Real.log_nonneg one_le_two)).2]
  have he : Real.exp (-(Real.log 2 * (1 * 1 + 1))) = 1 / 4 := by
    rw [show -(Real.log 2 * (1 * 1 + 1)) = -(2 * Real.log 2) by ring, Real.exp_neg,
      ← Real.log_rpow two_pos, Real.exp_log (by positivity)]
    norm_num
  rw [he]
  ring

-- Non-vacuity for `rL = 0`: without recombination the linkage never breaks, `τ = ∞`.
private theorem survival_top {L : ℝ} (t : ℝ) (_ : 0 ≤ t) :
    (Measure.dirac ()).real {_u : Unit | ENNReal.ofReal t < ⊤} = Real.exp (-(0 * L * t)) := by
  simp

-- For `rL = 0` the theorem's closed form agrees with the frequency `f₀ e^{-sT}` computed
-- directly, and its limit is `0`.
example {L s f₀ T : ℝ} (hs : 0 < s) (hT : 0 ≤ T) :
    f₀ * Real.exp (-(s * T)) =
        f₀ * ((0 * L + s * Real.exp (-(T * (0 * L + s)))) / (0 * L + s)) ∧
      Tendsto (fun T => f₀ * Real.exp (-(s * T))) atTop (𝓝 (f₀ * (0 * L / (0 * L + s)))) := by
  have h := expected_frequency (Measure.dirac ()) (r := 0) (L := L) hs f₀
    (τ := fun _ : Unit => ⊤) measurable_const (survival_top (L := L))
  simp only at h
  have hdirect : ∀ T, 0 ≤ T →
      ∫ _u : Unit, f₀ * Real.exp (-(s * (min (⊤ : ℝ≥0∞) (ENNReal.ofReal T)).toReal))
        ∂(Measure.dirac ()) = f₀ * Real.exp (-(s * T)) := by
    intro T hT
    simp [ENNReal.toReal_ofReal hT]
  refine ⟨(hdirect T hT).symm.trans (h.1 T hT).2, ?_⟩
  refine h.2.1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  exact hdirect T hT

-- The segregating case with `f_N = 1` and `f_H = 0` is the fixed case.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {r L s : ℝ}
    (hs : 0 < s) (f₀ : ℝ) {τ : Ω → ℝ≥0∞} (hτ : Measurable τ)
    (hsurv : ∀ t : ℝ, 0 ≤ t → P.real {ω | ENNReal.ofReal t < τ ω} = Real.exp (-(r * L * t)))
    (T : ℝ) (hT : 0 ≤ T) :
    ∫ ω, f₀ * (1 - 1 + 0) + (1 - 0) *
        (f₀ * Real.exp (-(s * (min (τ ω) (ENNReal.ofReal T)).toReal))) ∂P =
      ∫ ω, f₀ * Real.exp (-(s * (min (τ ω) (ENNReal.ofReal T)).toReal)) ∂P := by
  have h := expected_frequency P hs f₀ hτ hsurv
  simp only at h
  rw [h.2.2 1 0 T hT, (h.1 T hT).2]
  ring

-- A deleterious allele more frequent in the recipient than in the donor (`f_N < f_H`) makes the
-- introgressed allele rise: for `T > 0` and `f₀ > 0` the expectation exceeds `f₀`.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {r L s : ℝ}
    (hs : 0 < s) {f₀ : ℝ} (hf₀ : 0 < f₀) {τ : Ω → ℝ≥0∞} (hτ : Measurable τ)
    (hsurv : ∀ t : ℝ, 0 ≤ t → P.real {ω | ENNReal.ofReal t < τ ω} = Real.exp (-(r * L * t)))
    {fN fH T : ℝ} (hNH : fN < fH) (hT : 0 < T) :
    f₀ < ∫ ω, f₀ * (1 - fN + fH) + (fN - fH) *
        (f₀ * Real.exp (-(s * (min (τ ω) (ENNReal.ofReal T)).toReal))) ∂P := by
  have h := expected_frequency P hs f₀ hτ hsurv
  simp only at h
  have hρ : 0 ≤ r * L := by
    have h1 := (hsurv 1 zero_le_one).symm.trans_le (measureReal_le_one (μ := P))
    rw [mul_one, Real.exp_le_one_iff] at h1
    linarith
  have hpos : 0 < r * L + s := by linarith
  have he : Real.exp (-(T * (r * L + s))) < 1 :=
    Real.exp_lt_one_iff.2 (by nlinarith)
  have hg : (r * L + s * Real.exp (-(T * (r * L + s)))) / (r * L + s) < 1 := by
    rw [div_lt_one hpos]
    nlinarith
  rw [h.2.2 fN fH T hT.le]
  nlinarith [mul_pos hf₀ (mul_pos (sub_pos.2 hNH) (sub_pos.2 hg))]
