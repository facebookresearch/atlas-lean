/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Survival.CauseSpecificHazard
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential

/-!
# Tests for cause-specific and subdistribution hazards

Two causes with constant cause-specific hazards `a, b > 0`: the failure time `T` is exponential
with rate `a + b` and, independently of it, the cause is the cause of interest `true` with
probability `a / (a + b)`. Then, for `t ≥ 0`, `S(t) = exp (-(a + b) t)`,
`F_true(t) = a / (a + b) · (1 - exp (-(a + b) t))` and
`F_false(t) = b / (a + b) · (1 - exp (-(a + b) t))`; the cause-specific hazard of `true` is the
constant `a`, and its subdistribution hazard `a exp (-(a + b) t) / (1 - F_true(t))` is strictly
smaller at every `t > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open MathlibExt.Probability.Statistics.FineGray

namespace MathlibExtTest.Probability.Statistics.CauseSpecificHazard

variable {a b : ℝ}

/-- The probability `a / (a + b)` of the cause of interest, as a point of the unit interval. -/
noncomputable def pCause (ha : 0 < a) (hb : 0 < b) : unitInterval :=
  ⟨a / (a + b), div_nonneg ha.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- Two causes with constant cause-specific hazards `a` and `b`: `T ~ Exp(a + b)` and,
independently, the cause is `true` with probability `a / (a + b)`. -/
noncomputable def model (ha : 0 < a) (hb : 0 < b) : Measure (ℝ × Bool) :=
  (expMeasure (a + b)).prod (bernoulliMeasure true false (pCause ha hb))

theorem isProbabilityMeasure_model (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (model ha hb) := by
  have := isProbabilityMeasure_expMeasure (show 0 < a + b by linarith)
  unfold model
  infer_instance

theorem measurableSet_snd_eq (j : Bool) : MeasurableSet {ω : ℝ × Bool | ω.2 = j} :=
  (measurableSet_singleton j).preimage measurable_snd

theorem expMeasure_real_Iic (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure (a + b)).real (Iic t) = 1 - exp (-((a + b) * t)) := by
  have := isProbabilityMeasure_expMeasure (show 0 < a + b by linarith)
  rw [← cdf_eq_real, cdf_expMeasure_eq (by linarith)]
  simp only [ht, ↓reduceIte]

/-- `F_true(t) = a / (a + b) · (1 - exp (-(a + b) t))` for `t ≥ 0`. -/
theorem cif_model_true (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    cif (model ha hb) Prod.fst Prod.snd true t = a / (a + b) * (1 - exp (-((a + b) * t))) := by
  have hset : {ω : ℝ × Bool | ω.1 ≤ t ∧ ω.2 = true} = Iic t ×ˢ {true} := by
    ext ω
    simp
  rw [cif, hset, model, measureReal_prod_prod, expMeasure_real_Iic ha hb ht,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)]
  simp only [pCause]
  ring

/-- `F_false(t) = b / (a + b) · (1 - exp (-(a + b) t))` for `t ≥ 0`. -/
theorem cif_model_false (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    cif (model ha hb) Prod.fst Prod.snd false t = b / (a + b) * (1 - exp (-((a + b) * t))) := by
  have hset : {ω : ℝ × Bool | ω.1 ≤ t ∧ ω.2 = false} = Iic t ×ˢ {false} := by
    ext ω
    simp
  rw [cif, hset, model, measureReal_prod_prod, expMeasure_real_Iic ha hb ht,
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) rfl]
  simp only [pCause]
  field_simp
  ring

/-- `S(t) = exp (-(a + b) t)` for `t ≥ 0`. -/
theorem survival_model (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    survival (model ha hb) Prod.fst t = exp (-((a + b) * t)) := by
  have := isProbabilityMeasure_expMeasure (show 0 < a + b by linarith)
  have hset : {ω : ℝ × Bool | t < ω.1} = (Iic t)ᶜ ×ˢ univ := by
    ext ω
    simp
  rw [survival, hset, model, measureReal_prod_prod, probReal_compl_eq_one_sub measurableSet_Iic,
    expMeasure_real_Iic ha hb ht, probReal_univ]
  ring

/-- `F_true` has derivative `a exp (-(a + b) t)` at every `t > 0`. -/
theorem hasDerivAt_cif_model (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cif (model ha hb) Prod.fst Prod.snd true) (a * exp (-((a + b) * t))) t := by
  have hab : a + b ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s => -((a + b) * s)) (-((a + b) * 1)) t :=
    ((hasDerivAt_id t).const_mul (a + b)).neg
  have h2 := ((hasDerivAt_const t (1 : ℝ)).sub h1.exp).const_mul (a / (a + b))
  have hg : HasDerivAt (fun s => a / (a + b) * (1 - exp (-((a + b) * s))))
      (a * exp (-((a + b) * t))) t := by
    convert h2 using 1
    field_simp
    ring
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact cif_model_true ha hb (le_of_lt hs)

theorem continuousAt_cif_model (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ s in 𝓝[≥] t, ContinuousAt (cif (model ha hb) Prod.fst Prod.snd true) s := by
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s hs
  exact (hasDerivAt_cif_model ha hb hs).continuousAt

/-- Survival and the two cumulative incidences add up to one. -/
example (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    survival (model ha hb) Prod.fst t + cif (model ha hb) Prod.fst Prod.snd true t +
      cif (model ha hb) Prod.fst Prod.snd false t = 1 := by
  have := isProbabilityMeasure_model ha hb
  have h := survival_add_sum_cif (P := model ha hb) (J := Prod.snd) measurable_fst
    measurableSet_snd_eq t
  rw [Fintype.sum_bool] at h
  linarith

/-- The cause-specific hazard of the cause of interest is the constant `a`. -/
theorem causeSpecificHazard_model (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 < t) :
    causeSpecificHazard (model ha hb) Prod.fst Prod.snd true t = a := by
  have := isProbabilityMeasure_model ha hb
  rw [(hasCauseSpecificHazardAt_of_hasDerivWithinAt measurable_fst (measurableSet_snd_eq true)
    (hasDerivAt_cif_model ha hb ht).hasDerivWithinAt).causeSpecificHazard_eq,
    survival_model ha hb ht.le]
  field_simp

/-- The subdistribution hazard of the cause of interest in closed form,
`a exp (-(a + b) t) / (1 - F_true(t))`. -/
theorem subdistHazard_model (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 < t) :
    subdistHazard (model ha hb) Prod.fst Prod.snd true t =
      exp (-((a + b) * t)) / (1 - a / (a + b) * (1 - exp (-((a + b) * t)))) * a := by
  have := isProbabilityMeasure_model ha hb
  rw [subdistHazard_eq_div_one_sub_cif_mul measurable_fst (measurableSet_snd_eq true)
    (continuousAt_cif_model ha hb ht) (hasDerivAt_cif_model ha hb ht).hasDerivWithinAt
    (by rw [survival_model ha hb ht.le]; positivity), causeSpecificHazard_model ha hb ht,
    survival_model ha hb ht.le, cif_model_true ha hb ht.le]

/-- At every `t > 0` the competing cause has already occurred with positive probability, so the
subdistribution hazard is strictly smaller than the cause-specific hazard. -/
example (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 < t) :
    subdistHazard (model ha hb) Prod.fst Prod.snd true t <
      causeSpecificHazard (model ha hb) Prod.fst Prod.snd true t := by
  have := isProbabilityMeasure_model ha hb
  have hS : 0 < survival (model ha hb) Prod.fst t := by
    rw [survival_model ha hb ht.le]
    positivity
  have hc := continuousAt_cif_model ha hb ht
  have hd := (hasDerivAt_cif_model ha hb ht).hasDerivWithinAt (s := Ici t)
  refine lt_of_le_of_ne (subdistHazard_le_causeSpecificHazard measurable_fst
    (measurableSet_snd_eq true) hc hd hS) fun h => ?_
  have hiff := subdistHazard_eq_causeSpecificHazard_iff measurable_fst measurableSet_snd_eq hc hd
    hS (by rw [causeSpecificHazard_model ha hb ht]; exact ha)
  have hsum := hiff.1 h
  have herase : (Finset.univ.erase true : Finset Bool) = {false} := by decide
  rw [herase, Finset.sum_singleton, cif_model_false ha hb ht.le] at hsum
  have hpos : 0 < b / (a + b) * (1 - exp (-((a + b) * t))) := by
    have : exp (-((a + b) * t)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    exact mul_pos (div_pos hb (by linarith)) (by linarith)
  exact hpos.ne' hsum

end MathlibExtTest.Probability.Statistics.CauseSpecificHazard
