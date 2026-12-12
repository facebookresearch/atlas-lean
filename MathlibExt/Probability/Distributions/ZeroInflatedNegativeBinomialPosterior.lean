/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ZeroInflatedNegativeBinomial

/-!
# The dropout posterior of a zero-inflated negative binomial count

The zero-inflated negative binomial law of `zinbMeasure` forgets which branch produced a zero.
Keeping the gate alongside the observed count gives the joint law `zinbJointMeasure`, under
which the posterior probability that an observed zero came from the dropout gate rather than
from the negative-binomial component is

`p / (p + (1 - p) (θ / (θ + μ))ᶿ)`.

This is the quantity the scVI generative model reports for an observed zero.

## Main results

* `zinbJointMeasure_map_snd`: forgetting the gate returns `zinbMeasure`.
* `zinbJointMeasure_cond_dropout_zero`: the dropout posterior at an observed zero.

## References

* R. Lopez, J. Regier, M. B. Cole, M. I. Jordan and N. Yosef, *Deep generative modeling for
  single-cell transcriptomics*, Nature Methods 15 (2018), 1053–1058.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

/-- The gate and the observed count together: the dropout gate is kept beside the count it
produced, so that the branch of an observed zero can be conditioned on. Forgetting the gate
returns `zinbMeasure` (`zinbJointMeasure_map_snd`). -/
def zinbJointMeasure (p : I) (θ μ : ℝ) : Measure (Bool × ℕ) :=
  ((bernoulliMeasure true false p).prod (negBinomialMeasure θ μ)).map
    (fun z : Bool × ℕ => (z.1, if z.1 then 0 else z.2))

/-- Forgetting the gate in the joint law returns the zero-inflated negative binomial law. -/
theorem zinbJointMeasure_map_snd (p : I) (θ μ : ℝ) :
    (zinbJointMeasure p θ μ).map Prod.snd = zinbMeasure p θ μ := by
  rw [zinbJointMeasure, zinbMeasure, Measure.map_map measurable_snd (measurable_of_countable _)]
  rfl

/-- The joint law is a probability law for a gate in `[0,1]`, positive real size and
nonnegative negative-binomial mean. -/
theorem isProbabilityMeasure_zinbJointMeasure (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    IsProbabilityMeasure (zinbJointMeasure p θ μ) := by
  have := isProbabilityMeasure_negBinomialMeasure hθ hμ
  rw [zinbJointMeasure]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable _).aemeasurable).2 inferInstance

/-- The joint law splits into the dropout atom at `(true, 0)` and the retained
negative-binomial branch on `false`. -/
theorem zinbJointMeasure_eq_mixture (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    zinbJointMeasure p θ μ = unitInterval.toNNReal p • Measure.dirac (true, 0) +
      unitInterval.toNNReal (σ p) •
        (negBinomialMeasure θ μ).map (fun k : ℕ => ((false : Bool), k)) := by
  have := isProbabilityMeasure_negBinomialMeasure hθ hμ
  let f := fun z : Bool × ℕ => (z.1, if z.1 then 0 else z.2)
  have hf : Measurable f := measurable_of_countable _
  change (((bernoulliMeasure true false p).prod (negBinomialMeasure θ μ)).map f) = _
  rw [bernoulliMeasure_def, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_map hf measurable_prodMk_left, Measure.map_map hf measurable_prodMk_left]
  have h1 : f ∘ Prod.mk (true : Bool) = fun _ : ℕ => ((true : Bool), (0 : ℕ)) := by
    funext k; simp [f]
  have h2 : f ∘ Prod.mk (false : Bool) = fun k : ℕ => ((false : Bool), k) := by
    funext k; simp [f]
  rw [h1, h2, Measure.map_const]
  simp

/-- The dropout branch carries exactly the gate probability. -/
theorem zinbJointMeasure_real_dropout (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    (zinbJointMeasure p θ μ).real {((true : Bool), 0)} = (p : ℝ) := by
  have := isProbabilityMeasure_negBinomialMeasure hθ hμ
  have hpre : (fun k : ℕ => ((false : Bool), k)) ⁻¹' {((true : Bool), 0)} = (∅ : Set ℕ) := by
    ext k; simp
  rw [zinbJointMeasure_eq_mixture p hθ hμ, measureReal_add_apply,
    measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
  simp only [measureReal_def]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre]
  simp [unitInterval.coe_symm_eq]

/-- An observed zero has the dropout mass plus the negative-binomial zero mass. -/
theorem zinbJointMeasure_real_snd_zero (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    (zinbJointMeasure p θ μ).real {z : Bool × ℕ | z.2 = 0} =
      (p : ℝ) + (1 - (p : ℝ)) * negBinomialReal θ μ 0 := by
  have := isProbabilityMeasure_negBinomialMeasure hθ hμ
  have hpre : (fun k : ℕ => ((false : Bool), k)) ⁻¹' {z : Bool × ℕ | z.2 = 0} = ({0} : Set ℕ) := by
    ext k; simp
  rw [zinbJointMeasure_eq_mixture p hθ hμ, measureReal_add_apply,
    measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
  simp only [measureReal_def]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre]
  have hnb : ((negBinomialMeasure θ μ) {0}).toReal = negBinomialReal θ μ 0 := by
    rw [← measureReal_def]
    exact negBinomialMeasure_real_singleton hθ hμ 0
  rw [hnb]
  simp [unitInterval.coe_symm_eq]

/-- **Dropout posterior at an observed zero.** For a gate `p ∈ [0,1]`, positive real size `θ`
and nonnegative mean `μ`, the share of an observed zero that comes from the dropout gate is

`p / (p + (1 - p) (θ / (θ + μ))^θ)`,

the quantity scVI reports for an observed zero. -/
theorem zinbJointMeasure_posterior_dropout_zero (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    (zinbJointMeasure p θ μ).real {((true : Bool), 0)} /
        (zinbJointMeasure p θ μ).real {z : Bool × ℕ | z.2 = 0} =
      (p : ℝ) / ((p : ℝ) + (1 - (p : ℝ)) * (θ / (θ + μ)) ^ θ) := by
  have hnb : negBinomialReal θ μ 0 = (θ / (θ + μ)) ^ θ := by
    simp [negBinomialReal]
  rw [zinbJointMeasure_real_dropout p hθ hμ, zinbJointMeasure_real_snd_zero p hθ hμ, hnb]

end ProbabilityTheory
