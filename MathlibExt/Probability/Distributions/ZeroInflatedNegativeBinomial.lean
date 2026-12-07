/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance

/-!
# Zero-inflated negative binomial distribution

For positive real size, nonnegative NB mean and a gate in `[0,1]`, an independent Bernoulli
draw either replaces the count by zero or retains the whole NB draw. At an interior gate the
observed zero has positive contributions from both branches; at the endpoints only one remains.

Source: Risso et al. (2018), https://doi.org/10.1038/s41467-017-02554-5, Methods, equations
(1)–(3).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

/-- Push the product of a Bernoulli dropout gate `p ∈ [0,1]` and the canonical count measure
through the observation map. This is a probability law for real size `θ > 0` and mean `μ ≥ 0`. -/
def zinbMeasure (p : I) (θ μ : ℝ) : Measure ℕ :=
  ((bernoulliMeasure true false p).prod (negBinomialMeasure θ μ)).map
    (fun z : Bool × ℕ => if z.1 then 0 else z.2)

/-- At positive real size and nonnegative mean, the independent Bernoulli gate with probability
`p ∈ [0,1]` mixes a point mass at zero with the entire negative-binomial law. -/
theorem zinbMeasure_eq_mixture (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    zinbMeasure p θ μ = unitInterval.toNNReal p • Measure.dirac 0 +
      unitInterval.toNNReal (σ p) • negBinomialMeasure θ μ := by
  have := isProbabilityMeasure_negBinomialMeasure hθ hμ
  let f := fun z : Bool × ℕ => if z.1 then 0 else z.2
  have hf : Measurable f := measurable_of_countable _
  change (((bernoulliMeasure true false p).prod (negBinomialMeasure θ μ)).map f) = _
  rw [bernoulliMeasure_def, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.dirac_prod,
    Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left,
    Measure.map_map hf measurable_prodMk_left]
  change _ • (negBinomialMeasure θ μ).map (fun _ => 0) +
    _ • (negBinomialMeasure θ μ).map id = _
  simp

/-- The observed count is a probability law for every gate in `[0,1]`, positive real size,
and nonnegative negative-binomial mean. -/
theorem isProbabilityMeasure_zinbMeasure (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    IsProbabilityMeasure (zinbMeasure p θ μ) := by
  have := isProbabilityMeasure_negBinomialMeasure hθ hμ
  unfold zinbMeasure
  infer_instance

/-- For positive real size, nonnegative NB mean and `p ∈ [0,1]`, the observed singleton mass is
the structural-zero contribution plus the untruncated negative-binomial contribution. -/
theorem zinbMeasure_real_singleton (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) (k : ℕ) :
    (zinbMeasure p θ μ).real {k} = (if k = 0 then (p : ℝ) else 0) +
      (1 - (p : ℝ)) * negBinomialReal θ μ k := by
  have := isProbabilityMeasure_negBinomialMeasure hθ hμ
  rw [zinbMeasure_eq_mixture p hθ hμ, measureReal_add_apply, measureReal_nnreal_smul_apply,
    measureReal_nnreal_smul_apply, negBinomialMeasure_real_singleton hθ hμ]
  cases k <;> simp [measureReal_def, unitInterval.coe_symm_eq]

/-- For positive real size, nonnegative NB mean and `p ∈ [0,1]`, the observed zero mass is the
sum of the dropout and retained NB zero masses. Both are positive when `0 < p < 1`; the former
vanishes at `p = 0` and the latter at `p = 1`. -/
theorem zinbMeasure_real_zero (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    (zinbMeasure p θ μ).real {0} = (p : ℝ) + (1 - (p : ℝ)) * (θ / (θ + μ)) ^ θ := by
  simp [zinbMeasure_real_singleton p hθ hμ, negBinomialReal_zero]

/-- At positive real size, nonnegative NB mean and dropout probability `p < 1` in `[0,1]`,
the observed zero is strictly more probable than dropout because the retained NB can be zero. -/
theorem dropout_lt_zinbMeasure_real_zero (p : I) (hp : (p : ℝ) < 1) {θ μ : ℝ}
    (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    (p : ℝ) < (zinbMeasure p θ μ).real {0} := by
  rw [zinbMeasure_real_zero p hθ hμ]
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hp)
    (Real.rpow_pos_of_pos (div_pos hθ (add_pos_of_pos_of_nonneg hθ hμ)) _))

/-- With positive real size and nonnegative NB mean, no dropout leaves the NB law unchanged. -/
theorem zinbMeasure_no_dropout {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    zinbMeasure 0 θ μ = negBinomialMeasure θ μ := by simp [zinbMeasure_eq_mixture _ hθ hμ]

/-- With positive real size and nonnegative NB mean, certain dropout always returns zero. -/
theorem zinbMeasure_certain_dropout {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    zinbMeasure 1 θ μ = Measure.dirac 0 := by simp [zinbMeasure_eq_mixture _ hθ hμ]

/-- At zero NB mean and positive real size, any dropout probability in `[0,1]` gives only zeros. -/
theorem zinbMeasure_mean_zero (p : I) {θ : ℝ} (hθ : 0 < θ) :
    zinbMeasure p θ 0 = Measure.dirac 0 := by
  have h : negBinomialMeasure θ 0 = Measure.dirac 0 := by
    apply Measure.ext_of_singleton
    intro k
    rw [negBinomialMeasure_singleton, negBinomialReal_mean_zero hθ]
    cases k <;> simp
  simp [zinbMeasure_eq_mixture p hθ le_rfl, h, ← add_smul]

private theorem zinbMoment (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) {f : ℕ → ℝ} {m : ℝ}
    (hf : ∀ k, 0 ≤ f k) (hz : f 0 = 0) (hs : HasSum (fun k => f k * negBinomialReal θ μ k) m) :
    Integrable f (zinbMeasure p θ μ) ∧ (∫ k, f k ∂zinbMeasure p θ μ) = (1 - (p : ℝ)) * m := by
  obtain ⟨hi, he⟩ := integrable_and_integral_negBinomialMeasure_of_hasSum hθ hμ hf hs
  have hd : Integrable f (Measure.dirac 0) := integrable_dirac (by simp)
  rw [zinbMeasure_eq_mixture p hθ hμ]
  refine ⟨hd.smul_measure_nnreal.add_measure hi.smul_measure_nnreal, ?_⟩
  rw [integral_add_measure hd.smul_measure_nnreal hi.smul_measure_nnreal]
  simp [integral_smul_nnreal_measure, he, hz, NNReal.smul_def, unitInterval.coe_symm_eq]

/-- The expectation under the observed count law is the retained fraction times the NB mean:
`p ∈ [0,1]`, real inverse dispersion `θ > 0`, and `μ ≥ 0`. -/
theorem integral_zinbMeasure (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    (∫ k, (k : ℝ) ∂zinbMeasure p θ μ) = (1 - (p : ℝ)) * μ :=
  (zinbMoment p hθ hμ (fun k => Nat.cast_nonneg k) (by simp)
    (hasSum_mul_negBinomialReal hθ hμ)).2

/-- For gate `p ∈ [0,1]`, positive real size `θ` and NB mean `μ ≥ 0`, the observed variance is
`(1−p)(μ+μ²/θ) + p(1−p)μ²`. Either term can vanish. -/
theorem variance_zinbMeasure (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    variance (fun k : ℕ => (k : ℝ)) (zinbMeasure p θ μ) =
      (1 - (p : ℝ)) * (μ + μ ^ 2 / θ) + p * (1 - p) * μ ^ 2 := by
  have := isProbabilityMeasure_zinbMeasure p hθ hμ
  obtain ⟨hi, he⟩ := zinbMoment p hθ hμ (fun k : ℕ => sq_nonneg (k : ℝ))
    (by simp) (hasSum_sq_negBinomialReal hθ hμ)
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).2 hi),
    integral_zinbMeasure p hθ hμ]
  change (∫ k : ℕ, (k : ℝ) ^ 2 ∂zinbMeasure p θ μ) - _ = _
  rw [he]
  ring

end ProbabilityTheory
