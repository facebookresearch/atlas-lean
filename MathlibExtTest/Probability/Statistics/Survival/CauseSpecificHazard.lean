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
constant `a` at every `t ≥ 0`, its subdistribution hazard `a exp (-(a + b) t) / (1 - F_true(t))`
equals `a` at `t = 0` and is strictly smaller at every `t > 0`, and the bundled theorem
`subdistHazard_eq_and_le_causeSpecificHazard` applies, as `T > 0` and `F_true` is differentiable on
`[0, ∞)`.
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

/-- The smooth function `a / (a + b) · (1 - exp (-(a + b) t))`, which is `F_true` on `[0, ∞)`, has
derivative `a exp (-(a + b) t)`. -/
theorem hasDerivAt_cifFormula (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    HasDerivAt (fun s => a / (a + b) * (1 - exp (-((a + b) * s)))) (a * exp (-((a + b) * t)))
      t := by
  have hab : a + b ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s => -((a + b) * s)) (-((a + b) * 1)) t :=
    ((hasDerivAt_id t).const_mul (a + b)).neg
  have h2 := ((hasDerivAt_const t (1 : ℝ)).sub h1.exp).const_mul (a / (a + b))
  convert h2 using 1
  field_simp
  ring

/-- `F_true` has right derivative `a exp (-(a + b) t)` at every `t ≥ 0`. -/
theorem hasDerivWithinAt_cif_model (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (cif (model ha hb) Prod.fst Prod.snd true) (a * exp (-((a + b) * t))) (Ici t)
      t :=
  (hasDerivAt_cifFormula ha hb t).hasDerivWithinAt.congr
    (fun _ hs => cif_model_true ha hb (ht.trans hs)) (cif_model_true ha hb ht)

/-- `F_true` is differentiable on `[0, ∞)`, with a one-sided derivative at `0`. -/
theorem differentiableOn_cif_model (ha : 0 < a) (hb : 0 < b) :
    DifferentiableOn ℝ (cif (model ha hb) Prod.fst Prod.snd true) (Ici 0) := by
  have hg : DifferentiableOn ℝ (fun s => a / (a + b) * (1 - exp (-((a + b) * s)))) (Ici 0) :=
    fun s _ => (hasDerivAt_cifFormula ha hb s).differentiableAt.differentiableWithinAt
  exact hg.congr fun _ hs => cif_model_true ha hb hs

/-- The failure time is positive almost surely. -/
theorem ae_pos_model (ha : 0 < a) (hb : 0 < b) : ∀ᵐ ω ∂model ha hb, 0 < ω.1 := by
  have := isProbabilityMeasure_expMeasure (show 0 < a + b by linarith)
  rw [ae_iff]
  have hset : {ω : ℝ × Bool | ¬0 < ω.1} = Iic 0 ×ˢ univ := by
    ext ω
    simp
  rw [hset, model, Measure.prod_prod, ← ofReal_cdf, cdf_expMeasure_eq (by linarith)]
  simp

/-- Survival and the two cumulative incidences add up to one. -/
example (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    survival (model ha hb) Prod.fst t + cif (model ha hb) Prod.fst Prod.snd true t +
      cif (model ha hb) Prod.fst Prod.snd false t = 1 := by
  have := isProbabilityMeasure_model ha hb
  have h := survival_add_sum_cif (P := model ha hb) (J := Prod.snd) measurable_fst
    measurableSet_snd_eq t
  rw [Fintype.sum_bool] at h
  linarith

/-- The cause-specific hazard of the cause of interest is the constant `a` at every `t ≥ 0`. -/
theorem causeSpecificHazard_model (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    causeSpecificHazard (model ha hb) Prod.fst Prod.snd true t = a := by
  have := isProbabilityMeasure_model ha hb
  rw [(hasCauseSpecificHazardAt_of_hasDerivWithinAt measurable_fst (measurableSet_snd_eq true)
    (hasDerivWithinAt_cif_model ha hb ht)).causeSpecificHazard_eq, survival_model ha hb ht]
  field_simp

/-- The bundled theorem applies to the model at every `t ≥ 0`: the subdistribution hazard of the
cause of interest is `exp (-(a + b) t) / (1 - F_true(t)) · a`, it lies between `0` and the
cause-specific hazard `a`, and it equals `a` exactly when `F_false(t) = 0`. -/
theorem subdistHazard_model (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    subdistHazard (model ha hb) Prod.fst Prod.snd true t =
        exp (-((a + b) * t)) / (1 - a / (a + b) * (1 - exp (-((a + b) * t)))) * a ∧
      0 ≤ subdistHazard (model ha hb) Prod.fst Prod.snd true t ∧
      subdistHazard (model ha hb) Prod.fst Prod.snd true t ≤ a ∧
      (subdistHazard (model ha hb) Prod.fst Prod.snd true t = a ↔
        cif (model ha hb) Prod.fst Prod.snd false t = 0) := by
  have := isProbabilityMeasure_model ha hb
  have hS : 0 < survival (model ha hb) Prod.fst t := by
    rw [survival_model ha hb ht]
    positivity
  have h := subdistHazard_eq_and_le_causeSpecificHazard (J := Prod.snd) (c := true) measurable_fst
    measurableSet_snd_eq (ae_pos_model ha hb) (differentiableOn_cif_model ha hb) ht hS
  have herase : (Finset.univ.erase true : Finset Bool) = {false} := by decide
  rw [causeSpecificHazard_model ha hb ht, herase, Finset.sum_singleton] at h
  refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2 ha⟩
  rw [h.1.1, survival_model ha hb ht, cif_model_true ha hb ht]

/-- At every `t > 0` the competing cause has already occurred with positive probability, so the
subdistribution hazard is strictly smaller than the cause-specific hazard. -/
example (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 < t) :
    subdistHazard (model ha hb) Prod.fst Prod.snd true t <
      causeSpecificHazard (model ha hb) Prod.fst Prod.snd true t := by
  obtain ⟨-, -, hle, hiff⟩ := subdistHazard_model ha hb ht.le
  rw [causeSpecificHazard_model ha hb ht.le]
  refine lt_of_le_of_ne hle fun h => ?_
  have hsum := hiff.1 h
  rw [cif_model_false ha hb ht.le] at hsum
  have hpos : 0 < b / (a + b) * (1 - exp (-((a + b) * t))) := by
    have : exp (-((a + b) * t)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    exact mul_pos (div_pos hb (by linarith)) (by linarith)
  exact hpos.ne' hsum

/-- At `t = 0` no competing failure has occurred, and the two hazards are equal. -/
example (ha : 0 < a) (hb : 0 < b) :
    subdistHazard (model ha hb) Prod.fst Prod.snd true 0 =
      causeSpecificHazard (model ha hb) Prod.fst Prod.snd true 0 := by
  obtain ⟨-, -, -, hiff⟩ := subdistHazard_model ha hb le_rfl
  rw [causeSpecificHazard_model ha hb le_rfl]
  exact hiff.2 (by rw [cif_model_false ha hb le_rfl]; simp)

end MathlibExtTest.Probability.Statistics.CauseSpecificHazard
