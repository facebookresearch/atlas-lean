/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import CSLibExt.MachineLearning.Bayesian.NormalNormal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bayesian causal inference in multisensory perception

Gaussian source laws, independent observation densities, and normalized posteriors for
common and separate causes. The main theorem states likelihoods, posterior means,
normalization, integrability, and optimality under squared loss.

Source: K. P. Körding, U. Beierholm, W. J. Ma, S. Quartz, J. B. Tenenbaum and
L. Shams, "Causal inference in multisensory perception", PLoS ONE 2(9) (2007),
e943, https://doi.org/10.1371/journal.pone.0000943. Results, "Causal Bayesian
inference" and Figure 1; Methods, "Generative model", "Estimating the probability
of a common cause" (Equations 1–6), and "Optimally estimating the position"
(Equations 7–12). Equations 4, 11 and 12 allow the general prior mean `μP`.
-/

@[expose] public section

namespace WantedExt.Biology.MultisensoryCausalInferenceWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Law of the source locations, ordered visual then auditory: for `true` (common cause), one
location drawn from the Gaussian with mean `μP` and variance `σP²` and used for both coordinates;
for `false` (separate causes), two independent draws from that Gaussian. The Gaussian argument is
the variance. -/
noncomputable def sourceLaw (common : Bool) (μP σP : ℝ) : Measure (ℝ × ℝ) :=
  let prior := gaussianReal μP (σP ^ 2).toNNReal
  if common then prior.map (fun s => (s, s)) else prior.prod prior

/-- Independent visual and auditory Gaussian measurements conditional on source locations. -/
noncomputable def observationLaw (σV σA : ℝ) (s : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal s.1 (σV ^ 2).toNNReal).prod (gaussianReal s.2 (σA ^ 2).toNNReal)

/-- Conditional observation density in visual–auditory coordinate order: the product of the Gaussian
density with mean `s.1` and variance `σV²` at `x.1` and the Gaussian density with mean `s.2` and
variance `σA²` at `x.2`. -/
noncomputable def observationDensity (σV σA : ℝ) (s x : ℝ × ℝ) : ℝ :=
  gaussianPDFReal s.1 (σV ^ 2).toNNReal x.1 *
    gaussianPDFReal s.2 (σA ^ 2).toNNReal x.2

/-- Measurement likelihood obtained by integrating out the source locations. -/
noncomputable def likelihood (common : Bool) (μP σV σA σP : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ s, observationDensity σV σA s x ∂sourceLaw common μP σP

/-- Prior on the cause and source locations, with common-cause probability `pc`. -/
noncomputable def jointPrior (μP σP pc : ℝ) : Measure (Bool × (ℝ × ℝ)) :=
  ENNReal.ofReal pc • (sourceLaw true μP σP).map (fun s => (true, s)) +
    ENNReal.ofReal (1 - pc) • (sourceLaw false μP σP).map (fun s => (false, s))

/-- Normalized-density posterior for source locations with the cause fixed. -/
noncomputable def sourcePosterior (common : Bool) (μP σV σA σP : ℝ)
    (x : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (sourceLaw common μP σP).withDensity (fun s =>
    ENNReal.ofReal (observationDensity σV σA s x / likelihood common μP σV σA σP x))

/-- Normalized-density posterior on cause and source locations. Its normalizer
is the observation density integrated against the generative prior. -/
noncomputable def jointPosterior (μP σV σA σP pc : ℝ)
    (x : ℝ × ℝ) : Measure (Bool × (ℝ × ℝ)) :=
  let prior := jointPrior μP σP pc
  let evidence := ∫ z, observationDensity σV σA z.2 x ∂prior
  prior.withDensity (fun z => ENNReal.ofReal (observationDensity σV σA z.2 x / evidence))

private lemma variance_ne_zero (σ : ℝ) (hσ : 0 < σ) : (σ ^ 2).toNNReal ≠ 0 := by
  exact ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ))

private lemma observationLaw_density (σV σA : ℝ) (hV : 0 < σV) (hA : 0 < σA)
    (s : ℝ × ℝ) : observationLaw σV σA s =
      volume.withDensity (fun y => ENNReal.ofReal (observationDensity σV σA s y)) := by
  rw [observationLaw, gaussianReal_of_var_ne_zero _ (variance_ne_zero σV hV),
    gaussianReal_of_var_ne_zero _ (variance_ne_zero σA hA),
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  congr 1
  ext y
  exact (ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)).symm

private lemma sourceLaw_probability (common : Bool) (μP σP : ℝ) :
    IsProbabilityMeasure (sourceLaw common μP σP) := by
  cases common
  · simp only [sourceLaw, Bool.false_eq_true, ↓reduceIte]
    infer_instance
  · simp only [sourceLaw, ↓reduceIte]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_id.prodMk measurable_id).aemeasurable).mpr inferInstance

private noncomputable def causeMixture (Q₁ Q₂ : Measure (ℝ × ℝ)) (p : ℝ) :
    Measure (Bool × (ℝ × ℝ)) :=
  ENNReal.ofReal p • Q₁.map (fun s => (true, s)) +
    ENNReal.ofReal (1 - p) • Q₂.map (fun s => (false, s))

private lemma causeMixture_probability (Q₁ Q₂ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (causeMixture Q₁ Q₂ p) := by
  have : IsProbabilityMeasure (Q₁.map (fun s => (true, s))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have : IsProbabilityMeasure (Q₂.map (fun s => (false, s))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  constructor
  simp only [causeMixture, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp (sub_nonneg.mpr hp1)]
  simp

private lemma causeMixture_common (Q₁ Q₂ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (p : ℝ) (hp : 0 ≤ p) : ((causeMixture Q₁ Q₂ p) {z | z.1 = true}).toReal = p := by
  have hs : MeasurableSet {z : Bool × (ℝ × ℝ) | z.1 = true} :=
    measurable_fst (MeasurableSet.singleton true)
  change (ENNReal.ofReal p * (Q₁.map (fun s => (true, s))) {z | z.1 = true} +
    ENNReal.ofReal (1 - p) * (Q₂.map (fun s => (false, s))) {z | z.1 = true}).toReal = p
  rw [Measure.map_apply (f := fun s : ℝ × ℝ => (true, s)) (by fun_prop) hs,
    Measure.map_apply (f := fun s : ℝ × ℝ => (false, s)) (by fun_prop) hs]
  simp [Set.preimage, ENNReal.toReal_ofReal hp]

private lemma jointPrior_probability (μP σP pc : ℝ) (hpc : 0 < pc) (hpc_one : pc < 1) :
    IsProbabilityMeasure (jointPrior μP σP pc) := by
  have := sourceLaw_probability true μP σP
  have := sourceLaw_probability false μP σP
  exact causeMixture_probability (sourceLaw true μP σP) (sourceLaw false μP σP)
    pc hpc.le hpc_one.le

private lemma jointPrior_common (μP σP pc : ℝ) (hpc : 0 < pc) :
    ((jointPrior μP σP pc) {z | z.1 = true}).toReal = pc := by
  have := sourceLaw_probability true μP σP
  have := sourceLaw_probability false μP σP
  exact causeMixture_common (sourceLaw true μP σP) (sourceLaw false μP σP) pc hpc.le

private lemma gaussian_marginal (μ : ℝ) (v₀ v : ℝ≥0) (h₀ : v₀ ≠ 0) (hv : v ≠ 0)
    (x : ℝ) : (∫ s, gaussianPDFReal s v x ∂gaussianReal μ v₀) =
      gaussianPDFReal μ (v₀ + v) x := by
  rw [integral_gaussianReal_eq_integral_smul h₀]
  simp only [smul_eq_mul,
    Cslib.MachineLearning.Bayesian.gaussianPDFReal_mul_gaussianPDFReal μ h₀ hv]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _
    (Cslib.MachineLearning.Bayesian.normalPostVar_ne_zero h₀ hv), mul_one]

private lemma likelihood_separate (μP σV σA σP : ℝ)
    (hV : 0 < σV) (hA : 0 < σA) (hP : 0 < σP) (x : ℝ × ℝ) :
    likelihood false μP σV σA σP x =
      gaussianPDFReal μP (σV ^ 2 + σP ^ 2).toNNReal x.1 *
        gaussianPDFReal μP (σA ^ 2 + σP ^ 2).toNNReal x.2 := by
  simp only [likelihood, sourceLaw, Bool.false_eq_true, ↓reduceIte, observationDensity]
  rw [integral_prod_mul (fun s => gaussianPDFReal s (σV ^ 2).toNNReal x.1)
    (fun s => gaussianPDFReal s (σA ^ 2).toNNReal x.2),
    gaussian_marginal μP _ _ (variance_ne_zero σP hP)
    (variance_ne_zero σV hV), gaussian_marginal μP _ _ (variance_ne_zero σP hP)
    (variance_ne_zero σA hA)]
  simp [Real.toNNReal_add (sq_nonneg _) (sq_nonneg _), add_comm]

private lemma weighted_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → β) (hf : Measurable f)
    (w : β → ℝ≥0∞) (hw : Measurable w) :
    (μ.map f).withDensity w = (μ.withDensity (w ∘ f)).map f := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hg,
    lintegral_map (hw.mul hg) hf, lintegral_map hg hf]
  change (∫⁻ a, w (f a) * g (f a) ∂μ) =
    ∫⁻ a, (g ∘ f) a ∂μ.withDensity (w ∘ f)
  rw [lintegral_withDensity_eq_lintegral_mul _ (hw.comp hf) (hg.comp hf)]
  rfl

private lemma gaussian_weighted (μ : ℝ) (v₀ v : ℝ≥0) (h₀ : v₀ ≠ 0) (hv : v ≠ 0)
    (x : ℝ) : (gaussianReal μ v₀).withDensity (fun s =>
      ENNReal.ofReal (gaussianPDFReal s v x)) =
    ENNReal.ofReal (gaussianPDFReal μ (v₀ + v) x) •
      gaussianReal (Cslib.MachineLearning.Bayesian.normalPostMean μ v₀ v x)
        (Cslib.MachineLearning.Bayesian.normalPostVar v₀ v) := by
  rw [gaussianReal_of_var_ne_zero _ h₀, ← withDensity_mul _
    (measurable_gaussianPDF _ _) (by unfold gaussianPDFReal; fun_prop),
    gaussianReal_of_var_ne_zero _
      (Cslib.MachineLearning.Bayesian.normalPostVar_ne_zero h₀ hv)]
  have hpdf : (gaussianPDF μ v₀ * fun s => ENNReal.ofReal (gaussianPDFReal s v x)) =
      ENNReal.ofReal (gaussianPDFReal μ (v₀ + v) x) •
        gaussianPDF (Cslib.MachineLearning.Bayesian.normalPostMean μ v₀ v x)
          (Cslib.MachineLearning.Bayesian.normalPostVar v₀ v) := by
    ext s
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    exact Cslib.MachineLearning.Bayesian.gaussianPDF_mul_gaussianPDF μ h₀ hv s x
  rw [hpdf, withDensity_smul _ (measurable_gaussianPDF _ _)]

private lemma weighted_common (μ : ℝ) (v₀ vV vA : ℝ≥0)
    (h₀ : v₀ ≠ 0) (hV : vV ≠ 0) (hA : vA ≠ 0) (xV xA : ℝ) :
    ((gaussianReal μ v₀).map (fun s => (s, s))).withDensity (fun s =>
      ENNReal.ofReal (gaussianPDFReal s.1 vV xV * gaussianPDFReal s.2 vA xA)) =
    let mV := Cslib.MachineLearning.Bayesian.normalPostMean μ v₀ vV xV
    let vPV := Cslib.MachineLearning.Bayesian.normalPostVar v₀ vV
    ENNReal.ofReal (gaussianPDFReal μ (v₀ + vV) xV *
      gaussianPDFReal mV (vPV + vA) xA) •
      (gaussianReal (Cslib.MachineLearning.Bayesian.normalPostMean mV vPV vA xA)
        (Cslib.MachineLearning.Bayesian.normalPostVar vPV vA)).map (fun s => (s, s)) := by
  rw [weighted_map _ _ (by fun_prop) _ (by unfold gaussianPDFReal; fun_prop)]
  dsimp only [Function.comp_def]
  have heq : (fun s : ℝ => ENNReal.ofReal
      (gaussianPDFReal s vV xV * gaussianPDFReal s vA xA)) =
      (fun s => ENNReal.ofReal (gaussianPDFReal s vV xV)) *
        (fun s => ENNReal.ofReal (gaussianPDFReal s vA xA)) := by
    ext s
    exact ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)
  rw [heq, withDensity_mul _ (by unfold gaussianPDFReal; fun_prop)
    (by unfold gaussianPDFReal; fun_prop), gaussian_weighted μ v₀ vV h₀ hV,
    withDensity_smul_measure, gaussian_weighted _ _ vA
      (Cslib.MachineLearning.Bayesian.normalPostVar_ne_zero h₀ hV) hA,
    smul_smul, Measure.map_smul _ (by fun_prop),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

private lemma weighted_separate (μ : ℝ) (v₀ vV vA : ℝ≥0)
    (h₀ : v₀ ≠ 0) (hV : vV ≠ 0) (hA : vA ≠ 0) (xV xA : ℝ) :
    ((gaussianReal μ v₀).prod (gaussianReal μ v₀)).withDensity (fun s =>
      ENNReal.ofReal (gaussianPDFReal s.1 vV xV * gaussianPDFReal s.2 vA xA)) =
    ENNReal.ofReal (gaussianPDFReal μ (v₀ + vV) xV * gaussianPDFReal μ (v₀ + vA) xA) •
      (gaussianReal (Cslib.MachineLearning.Bayesian.normalPostMean μ v₀ vV xV)
        (Cslib.MachineLearning.Bayesian.normalPostVar v₀ vV)).prod
      (gaussianReal (Cslib.MachineLearning.Bayesian.normalPostMean μ v₀ vA xA)
        (Cslib.MachineLearning.Bayesian.normalPostVar v₀ vA)) := by
  simp only [ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rw [← prod_withDensity
    (f := fun s : ℝ => ENNReal.ofReal (gaussianPDFReal s vV xV))
    (g := fun s : ℝ => ENNReal.ofReal (gaussianPDFReal s vA xA))
    (by unfold gaussianPDFReal; fun_prop) (by unfold gaussianPDFReal; fun_prop),
    gaussian_weighted μ v₀ vV h₀ hV,
    gaussian_weighted μ v₀ vA h₀ hA, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

private lemma normalMean_precision (μ x : ℝ) (v₀ v : ℝ≥0) (h₀ : v₀ ≠ 0) (hv : v ≠ 0) :
    Cslib.MachineLearning.Bayesian.normalPostMean μ v₀ v x =
      (x / (v : ℝ) + μ / (v₀ : ℝ)) / (1 / (v : ℝ) + 1 / (v₀ : ℝ)) := by
  have h₀' : (v₀ : ℝ) ≠ 0 := by exact_mod_cast h₀
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hs : (v₀ : ℝ) + v ≠ 0 := by positivity
  unfold Cslib.MachineLearning.Bayesian.normalPostMean
  field_simp
  ring

private lemma commonMean_precision (μ xV xA : ℝ) (v₀ vV vA : ℝ≥0)
    (h₀ : v₀ ≠ 0) (hV : vV ≠ 0) (hA : vA ≠ 0) :
    Cslib.MachineLearning.Bayesian.normalPostMean
      (Cslib.MachineLearning.Bayesian.normalPostMean μ v₀ vV xV)
      (Cslib.MachineLearning.Bayesian.normalPostVar v₀ vV) vA xA =
    (xV / (vV : ℝ) + xA / (vA : ℝ) + μ / (v₀ : ℝ)) /
      (1 / (vV : ℝ) + 1 / (vA : ℝ) + 1 / (v₀ : ℝ)) := by
  have h₀' : (0 : ℝ) < v₀ := by positivity
  have hV' : (0 : ℝ) < vV := by positivity
  have hA' : (0 : ℝ) < vA := by positivity
  have hs : (v₀ : ℝ) + vV ≠ 0 := by positivity
  simp only [Cslib.MachineLearning.Bayesian.normalPostMean,
    Cslib.MachineLearning.Bayesian.normalPostVar, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_add]
  field_simp
  ring

private lemma weighted_normalize {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure ν] (w : α → ℝ)
    (hw : Measurable w) (hwn : ∀ s, 0 ≤ w s) (k : ℝ) (hk : 0 < k)
    (he : μ.withDensity (fun s => ENNReal.ofReal (w s)) = ENNReal.ofReal k • ν) :
    (∫ s, w s ∂μ) = k ∧
      μ.withDensity (fun s => ENNReal.ofReal (w s / k)) = ν := by
  constructor
  · have hi : (∫ s, (1 : ℝ) ∂μ.withDensity (fun s => ENNReal.ofReal (w s))) =
        ∫ s, w s ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
      simp [ENNReal.toReal_ofReal (hwn _)]
    rw [he, integral_smul_measure] at hi
    simpa [ENNReal.toReal_ofReal hk.le] using hi.symm
  · have heq : (fun s => ENNReal.ofReal (w s / k)) =
        ENNReal.ofReal k⁻¹ • (fun s => ENNReal.ofReal (w s)) := by
      ext s
      simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      rw [mul_comm, ENNReal.ofReal_mul (inv_nonneg.mpr hk.le)]
    rw [heq, withDensity_smul _ hw.ennreal_ofReal, he, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hk.le), inv_mul_cancel₀ hk.ne']
    simp

private lemma observationDensity_measurable (σV σA : ℝ) (x : ℝ × ℝ) :
    Measurable (fun s => observationDensity σV σA s x) := by
  unfold observationDensity gaussianPDFReal
  fun_prop

private lemma observationDensity_nonneg (σV σA : ℝ) (s x : ℝ × ℝ) :
    0 ≤ observationDensity σV σA s x :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

private lemma gaussianPair_moments (μV μA : ℝ) (vV vA : ℝ≥0) :
    let Q := (gaussianReal μV vV).prod (gaussianReal μA vA)
    Integrable (fun s => s.1) Q ∧ Integrable (fun s => s.2) Q ∧
      (∫ s, s.1 ∂Q) = μV ∧ (∫ s, s.2 ∂Q) = μA ∧
      (∀ t : ℝ, Integrable (fun s => (s.1 - t) ^ 2) Q ∧
        Integrable (fun s => (s.2 - t) ^ 2) Q) := by
  dsimp only
  have hV := memLp_id_gaussianReal (μ := μV) (v := vV) 2
  have hA := memLp_id_gaussianReal (μ := μA) (v := vA) 2
  have hiV := hV.integrable (by norm_num)
  have hiA := hA.integrable (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (measurePreserving_fst.integrable_comp measurable_id.aestronglyMeasurable).mpr hiV
  · exact (measurePreserving_snd.integrable_comp measurable_id.aestronglyMeasurable).mpr hiA
  · have he : (fun s : ℝ × ℝ => s.1) = (fun s => s.1 * (1 : ℝ)) := by ext s; simp
    rw [he, integral_prod_mul (fun s : ℝ => s) (fun _ : ℝ => 1)]
    simp [integral_id_gaussianReal]
  · have he : (fun s : ℝ × ℝ => s.2) = (fun s => (1 : ℝ) * s.2) := by ext s; simp
    rw [he, integral_prod_mul (fun _ : ℝ => 1) (fun s : ℝ => s)]
    simp [integral_id_gaussianReal]
  · intro t
    have htV : Integrable (fun s : ℝ => (s - t) ^ 2) (gaussianReal μV vV) :=
      (hV.sub (memLp_const t)).integrable_sq
    have htA : Integrable (fun s : ℝ => (s - t) ^ 2) (gaussianReal μA vA) :=
      (hA.sub (memLp_const t)).integrable_sq
    exact ⟨(measurePreserving_fst.integrable_comp (by fun_prop)).mpr htV,
      (measurePreserving_snd.integrable_comp (by fun_prop)).mpr htA⟩

private lemma gaussianDiagonal_moments (μ : ℝ) (v : ℝ≥0) :
    let Q := (gaussianReal μ v).map (fun s => (s, s))
    Integrable (fun s => s.1) Q ∧ Integrable (fun s => s.2) Q ∧
      (∫ s, s.1 ∂Q) = μ ∧ (∫ s, s.2 ∂Q) = μ ∧
      (∀ t : ℝ, Integrable (fun s => (s.1 - t) ^ 2) Q ∧
        Integrable (fun s => (s.2 - t) ^ 2) Q) := by
  dsimp only
  have h := memLp_id_gaussianReal (μ := μ) (v := v) 2
  have hi := h.integrable (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hi
  · exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hi
  · rw [integral_map (by fun_prop) (by fun_prop)]
    exact integral_id_gaussianReal
  · rw [integral_map (by fun_prop) (by fun_prop)]
    exact integral_id_gaussianReal
  · intro t
    have ht : Integrable (fun s : ℝ => (s - t) ^ 2) (gaussianReal μ v) :=
      (h.sub (memLp_const t)).integrable_sq
    exact ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).mpr ht,
      (integrable_map_measure (by fun_prop) (by fun_prop)).mpr ht⟩

private lemma common_likelihood_closed (μ xV xA : ℝ) (v₀ vV vA : ℝ≥0)
    (h₀ : v₀ ≠ 0) (hV : vV ≠ 0) (hA : vA ≠ 0) :
    let D : ℝ := vV * vA + vV * v₀ + vA * v₀
    gaussianPDFReal μ (v₀ + vV) xV *
      gaussianPDFReal (Cslib.MachineLearning.Bayesian.normalPostMean μ v₀ vV xV)
        (Cslib.MachineLearning.Bayesian.normalPostVar v₀ vV + vA) xA =
    1 / (2 * Real.pi * Real.sqrt D) *
      Real.exp (-((xV - xA) ^ 2 * (v₀ : ℝ) + (xV - μ) ^ 2 * (vA : ℝ) +
        (xA - μ) ^ 2 * (vV : ℝ)) / (2 * D)) := by
  dsimp only
  have hp : (0 : ℝ) < v₀ := by positivity
  have hV' : (0 : ℝ) < vV := by positivity
  have hA' : (0 : ℝ) < vA := by positivity
  have hs : (v₀ : ℝ) + vV ≠ 0 := by positivity
  have hD : (vV : ℝ) * vA + vV * v₀ + vA * v₀ ≠ 0 := by positivity
  simp only [gaussianPDFReal, Cslib.MachineLearning.Bayesian.normalPostMean,
    Cslib.MachineLearning.Bayesian.normalPostVar, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_div]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, ← Real.sqrt_mul (by positivity)]
  have hd : (2 * Real.pi * ((v₀ : ℝ) + vV)) *
      (2 * Real.pi * ((v₀ : ℝ) * vV / ((v₀ : ℝ) + vV) + vA)) =
      (2 * Real.pi) ^ 2 * ((vV : ℝ) * vA + vV * v₀ + vA * v₀) := by
    field_simp
    ring
  rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  simp only [one_div]
  congr 1
  apply congrArg Real.exp
  field_simp
  ring

private lemma mean_minimizes_loss {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) (hf : Integrable f μ)
    (hsq : ∀ t : ℝ, Integrable (fun s => (f s - t) ^ 2) μ) (t : ℝ) :
    (∫ s, (f s - ∫ u, f u ∂μ) ^ 2 ∂μ) ≤ ∫ s, (f s - t) ^ 2 ∂μ := by
  let m := ∫ s, f s ∂μ
  have hc : Integrable (fun s => f s - m) μ := hf.sub (integrable_const m)
  have hm : (∫ s, (f s - m) ∂μ) = 0 := by
    rw [integral_sub hf (integrable_const m)]
    simp [m]
  have hp : (fun s => (f s - t) ^ 2) =
      fun s => (f s - m) ^ 2 + 2 * (m - t) * (f s - m) + (m - t) ^ 2 := by
    ext s
    ring
  have hi : (∫ s, (f s - t) ^ 2 ∂μ) =
      (∫ s, (f s - m) ^ 2 ∂μ) + (m - t) ^ 2 := by
    rw [hp, integral_add
      (f := fun s => (f s - m) ^ 2 + 2 * (m - t) * (f s - m))
      (g := fun _ => (m - t) ^ 2) ((hsq m).add (hc.const_mul (2 * (m - t))))
      (integrable_const ((m - t) ^ 2)),
      integral_add (f := fun s => (f s - m) ^ 2)
        (g := fun s => 2 * (m - t) * (f s - m))
        (hsq m) (hc.const_mul (2 * (m - t))), integral_const_mul, hm]
    simp
  rw [hi]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma causeMixture_integrable (Q₁ Q₂ : Measure (ℝ × ℝ)) (p : ℝ)
    (f : Bool × (ℝ × ℝ) → ℝ) (hf : Measurable f)
    (h₁ : Integrable (fun s => f (true, s)) Q₁)
    (h₂ : Integrable (fun s => f (false, s)) Q₂) : Integrable f (causeMixture Q₁ Q₂ p) := by
  have h₁' : Integrable f (Q₁.map (fun s => (true, s))) :=
    (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mpr h₁
  have h₂' : Integrable f (Q₂.map (fun s => (false, s))) :=
    (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mpr h₂
  exact (h₁'.smul_measure ENNReal.ofReal_ne_top).add_measure
    (h₂'.smul_measure ENNReal.ofReal_ne_top)

private lemma causeMixture_integral (Q₁ Q₂ : Measure (ℝ × ℝ)) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool × (ℝ × ℝ) → ℝ) (hf : Measurable f)
    (h₁ : Integrable (fun s => f (true, s)) Q₁)
    (h₂ : Integrable (fun s => f (false, s)) Q₂) :
    (∫ z, f z ∂causeMixture Q₁ Q₂ p) =
      p * (∫ s, f (true, s) ∂Q₁) + (1 - p) * ∫ s, f (false, s) ∂Q₂ := by
  have h₁' : Integrable f (Q₁.map (fun s => (true, s))) :=
    (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mpr h₁
  have h₂' : Integrable f (Q₂.map (fun s => (false, s))) :=
    (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mpr h₂
  rw [causeMixture, integral_add_measure (h₁'.smul_measure ENNReal.ofReal_ne_top)
    (h₂'.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_map (by fun_prop) hf.aestronglyMeasurable,
    integral_map (by fun_prop) hf.aestronglyMeasurable]
  simp [ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma causeMixture_weighted (Q₁ Q₂ P₁ P₂ : Measure (ℝ × ℝ))
    (pc k₁ k₂ : ℝ) (w : ℝ × ℝ → ℝ) (hw : Measurable w)
    (h₁ : Q₁.withDensity (fun s => ENNReal.ofReal (w s)) = ENNReal.ofReal k₁ • P₁)
    (h₂ : Q₂.withDensity (fun s => ENNReal.ofReal (w s)) = ENNReal.ofReal k₂ • P₂)
    (hc : 0 < pc) (hc1 : pc < 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    let e := pc * k₁ + (1 - pc) * k₂
    (causeMixture Q₁ Q₂ pc).withDensity (fun z => ENNReal.ofReal (w z.2)) =
      ENNReal.ofReal e • causeMixture P₁ P₂ (pc * k₁ / e) := by
  dsimp only
  have he : 0 < pc * k₁ + (1 - pc) * k₂ := by positivity
  have hq : 0 ≤ pc * k₁ / (pc * k₁ + (1 - pc) * k₂) := by positivity
  have hq1 : pc * k₁ / (pc * k₁ + (1 - pc) * k₂) ≤ 1 := by
    apply (div_le_one he).mpr
    nlinarith
  have hqp : 1 - pc * k₁ / (pc * k₁ + (1 - pc) * k₂) =
      (1 - pc) * k₂ / (pc * k₁ + (1 - pc) * k₂) := by
    field_simp
    ring
  rw [causeMixture, withDensity_add_measure, withDensity_smul_measure,
    withDensity_smul_measure,
    weighted_map Q₁ (fun s => (true, s)) (by fun_prop)
      (fun z => ENNReal.ofReal (w z.2)) (hw.comp measurable_snd).ennreal_ofReal,
    weighted_map Q₂ (fun s => (false, s)) (by fun_prop)
      (fun z => ENNReal.ofReal (w z.2)) (hw.comp measurable_snd).ennreal_ofReal]
  dsimp only [Function.comp_def]
  rw [h₁, h₂, Measure.map_smul _ (by fun_prop), Measure.map_smul _ (by fun_prop),
    smul_smul, smul_smul, causeMixture, smul_add, smul_smul, smul_smul,
    ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (sub_nonneg.mpr hc1.le),
    ← ENNReal.ofReal_mul he.le, ← ENNReal.ofReal_mul he.le]
  congr 1
  · congr 1
    field_simp
  · rw [hqp]
    congr 1
    field_simp

private lemma weighted_recover {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (w : α → ℝ) (hw : Measurable w) (k : ℝ) (hk : 0 < k) :
    μ.withDensity (fun s => ENNReal.ofReal (w s)) =
      ENNReal.ofReal k • μ.withDensity (fun s => ENNReal.ofReal (w s / k)) := by
  rw [← withDensity_smul _ (hw.div_const k).ennreal_ofReal]
  congr 1
  ext s
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul hk.le]
  congr 1
  field_simp

private lemma joint_posterior_data (μP σV σA σP pc : ℝ) (x : ℝ × ℝ)
    (hpc : 0 < pc) (hpc1 : pc < 1)
    (hL₁ : 0 < likelihood true μP σV σA σP x)
    (hL₂ : 0 < likelihood false μP σV σA σP x)
    (hP₁ : IsProbabilityMeasure (sourcePosterior true μP σV σA σP x))
    (hP₂ : IsProbabilityMeasure (sourcePosterior false μP σV σA σP x))
    (hi₁V : Integrable (fun s => s.1) (sourcePosterior true μP σV σA σP x))
    (hi₁A : Integrable (fun s => s.2) (sourcePosterior true μP σV σA σP x))
    (hi₂V : Integrable (fun s => s.1) (sourcePosterior false μP σV σA σP x))
    (hi₂A : Integrable (fun s => s.2) (sourcePosterior false μP σV σA σP x))
    (hsq₁ : ∀ t : ℝ, Integrable (fun s => (s.1 - t) ^ 2)
      (sourcePosterior true μP σV σA σP x) ∧ Integrable (fun s => (s.2 - t) ^ 2)
      (sourcePosterior true μP σV σA σP x))
    (hsq₂ : ∀ t : ℝ, Integrable (fun s => (s.1 - t) ^ 2)
      (sourcePosterior false μP σV σA σP x) ∧ Integrable (fun s => (s.2 - t) ^ 2)
      (sourcePosterior false μP σV σA σP x)) :
    let P := jointPosterior μP σV σA σP pc x
    let q := (P {z | z.1 = true}).toReal
    let meanV := ∫ z, z.2.1 ∂P
    let meanA := ∫ z, z.2.2 ∂P
    q = pc * likelihood true μP σV σA σP x /
      (pc * likelihood true μP σV σA σP x + (1 - pc) * likelihood false μP σV σA σP x) ∧
    IsProbabilityMeasure P ∧ Integrable (fun z => z.2.1) P ∧
    Integrable (fun z => z.2.2) P ∧
    meanV = q * (∫ s, s.1 ∂sourcePosterior true μP σV σA σP x) +
      (1 - q) * (∫ s, s.1 ∂sourcePosterior false μP σV σA σP x) ∧
    meanA = q * (∫ s, s.2 ∂sourcePosterior true μP σV σA σP x) +
      (1 - q) * (∫ s, s.2 ∂sourcePosterior false μP σV σA σP x) ∧
    (∀ t : ℝ, Integrable (fun z => (z.2.1 - t) ^ 2) P ∧
      Integrable (fun z => (z.2.2 - t) ^ 2) P) ∧
    (∀ t : ℝ, (∫ z, (z.2.1 - meanV) ^ 2 ∂P) ≤ ∫ z, (z.2.1 - t) ^ 2 ∂P) ∧
    (∀ t : ℝ, (∫ z, (z.2.2 - meanA) ^ 2 ∂P) ≤ ∫ z, (z.2.2 - t) ^ 2 ∂P) := by
  dsimp only
  let P₁ := sourcePosterior true μP σV σA σP x
  let P₂ := sourcePosterior false μP σV σA σP x
  let k₁ := likelihood true μP σV σA σP x
  let k₂ := likelihood false μP σV σA σP x
  let e := pc * k₁ + (1 - pc) * k₂
  let p := pc * k₁ / e
  have he : 0 < e := by dsimp [e]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    apply (div_le_one he).mpr
    dsimp [e]
    nlinarith
  let Q := causeMixture P₁ P₂ p
  have hQ : IsProbabilityMeasure Q := causeMixture_probability P₁ P₂ p hp hp1
  have hw := observationDensity_measurable σV σA x
  have hw₁ := weighted_recover (sourceLaw true μP σP) _ hw k₁ hL₁
  have hw₂ := weighted_recover (sourceLaw false μP σP) _ hw k₂ hL₂
  have hwP : (jointPrior μP σP pc).withDensity (fun z =>
      ENNReal.ofReal (observationDensity σV σA z.2 x)) = ENNReal.ofReal e • Q :=
    causeMixture_weighted (sourceLaw true μP σP) (sourceLaw false μP σP) P₁ P₂
      pc k₁ k₂ (fun s => observationDensity σV σA s x) hw hw₁ hw₂ hpc hpc1 hL₁ hL₂
  have hnP := weighted_normalize (jointPrior μP σP pc) Q
    (fun z : Bool × (ℝ × ℝ) => observationDensity σV σA z.2 x) (hw.comp measurable_snd)
    (fun z => observationDensity_nonneg σV σA z.2 x) e he hwP
  have hP : jointPosterior μP σV σA σP pc x = Q := by
    simpa only [jointPosterior, hnP.1] using hnP.2
  have hq : ((jointPosterior μP σV σA σP pc x) {z | z.1 = true}).toReal = p := by
    rw [hP]
    exact causeMixture_common P₁ P₂ p hp
  have hiV : Integrable (fun z => z.2.1) Q :=
    causeMixture_integrable P₁ P₂ p _ (by fun_prop) hi₁V hi₂V
  have hiA : Integrable (fun z => z.2.2) Q :=
    causeMixture_integrable P₁ P₂ p _ (by fun_prop) hi₁A hi₂A
  have hsq : ∀ t : ℝ, Integrable (fun z => (z.2.1 - t) ^ 2) Q ∧
      Integrable (fun z => (z.2.2 - t) ^ 2) Q := by
    intro t
    exact ⟨causeMixture_integrable P₁ P₂ p _ (by fun_prop) (hsq₁ t).1 (hsq₂ t).1,
      causeMixture_integrable P₁ P₂ p _ (by fun_prop) (hsq₁ t).2 (hsq₂ t).2⟩
  refine ⟨hq, ?_⟩
  rw [hq, hP]
  exact ⟨hQ, hiV, hiA,
    causeMixture_integral P₁ P₂ p hp hp1 _ (by fun_prop) hi₁V hi₂V,
    causeMixture_integral P₁ P₂ p hp hp1 _ (by fun_prop) hi₁A hi₂A, hsq,
    fun t => mean_minimizes_loss Q _ hiV (fun t => (hsq t).1) t,
    fun t => mean_minimizes_loss Q _ hiA (fun t => (hsq t).2) t⟩

private lemma fixed_posteriors (μP σV σA σP : ℝ)
    (hσV : 0 < σV) (hσA : 0 < σA) (hσP : 0 < σP) (xV xA : ℝ) :
    let x := (xV, xA)
    let D := σV ^ 2 * σA ^ 2 + σV ^ 2 * σP ^ 2 + σA ^ 2 * σP ^ 2
    let L₁ := likelihood true μP σV σA σP x
    let L₂ := likelihood false μP σV σA σP x
    let P₁ := sourcePosterior true μP σV σA σP x
    let P₂ := sourcePosterior false μP σV σA σP x
    let fused := (xV / σV ^ 2 + xA / σA ^ 2 + μP / σP ^ 2) /
      (1 / σV ^ 2 + 1 / σA ^ 2 + 1 / σP ^ 2)
    let separateV := (xV / σV ^ 2 + μP / σP ^ 2) / (1 / σV ^ 2 + 1 / σP ^ 2)
    let separateA := (xA / σA ^ 2 + μP / σP ^ 2) / (1 / σA ^ 2 + 1 / σP ^ 2)
    L₁ = 1 / (2 * Real.pi * Real.sqrt D) *
      Real.exp (-((xV - xA) ^ 2 * σP ^ 2 + (xV - μP) ^ 2 * σA ^ 2 +
        (xA - μP) ^ 2 * σV ^ 2) / (2 * D)) ∧
    L₂ = gaussianPDFReal μP (σV ^ 2 + σP ^ 2).toNNReal xV *
      gaussianPDFReal μP (σA ^ 2 + σP ^ 2).toNNReal xA ∧
    0 < L₁ ∧ 0 < L₂ ∧ IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
    Integrable (fun s => s.1) P₁ ∧ Integrable (fun s => s.2) P₁ ∧
    Integrable (fun s => s.1) P₂ ∧ Integrable (fun s => s.2) P₂ ∧
    (∫ s, s.1 ∂P₁) = fused ∧ (∫ s, s.2 ∂P₁) = fused ∧
    (∫ s, s.1 ∂P₂) = separateV ∧ (∫ s, s.2 ∂P₂) = separateA ∧
    (∀ t : ℝ, Integrable (fun s => (s.1 - t) ^ 2) P₁ ∧
      Integrable (fun s => (s.2 - t) ^ 2) P₁) ∧
    (∀ t : ℝ, Integrable (fun s => (s.1 - t) ^ 2) P₂ ∧
      Integrable (fun s => (s.2 - t) ^ 2) P₂) := by
  dsimp only
  let v₀ := (σP ^ 2).toNNReal
  let vV := (σV ^ 2).toNNReal
  let vA := (σA ^ 2).toNNReal
  have h₀ : v₀ ≠ 0 := variance_ne_zero σP hσP
  have hV : vV ≠ 0 := variance_ne_zero σV hσV
  have hA : vA ≠ 0 := variance_ne_zero σA hσA
  let mV := Cslib.MachineLearning.Bayesian.normalPostMean μP v₀ vV xV
  let mA := Cslib.MachineLearning.Bayesian.normalPostMean μP v₀ vA xA
  let vPV := Cslib.MachineLearning.Bayesian.normalPostVar v₀ vV
  let vPA := Cslib.MachineLearning.Bayesian.normalPostVar v₀ vA
  let mF := Cslib.MachineLearning.Bayesian.normalPostMean mV vPV vA xA
  let vF := Cslib.MachineLearning.Bayesian.normalPostVar vPV vA
  let k₁ := gaussianPDFReal μP (v₀ + vV) xV * gaussianPDFReal mV (vPV + vA) xA
  let k₂ := gaussianPDFReal μP (v₀ + vV) xV * gaussianPDFReal μP (v₀ + vA) xA
  let Q₁ := (gaussianReal mF vF).map (fun s => (s, s))
  let Q₂ := (gaussianReal mV vPV).prod (gaussianReal mA vPA)
  have hQ₁ : IsProbabilityMeasure Q₁ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hQ₂ : IsProbabilityMeasure Q₂ := inferInstance
  have hk₁ : 0 < k₁ := mul_pos (gaussianPDFReal_pos _ _ _ (by positivity))
    (gaussianPDFReal_pos _ _ _ (by positivity))
  have hk₂ : 0 < k₂ := mul_pos (gaussianPDFReal_pos _ _ _ (by positivity))
    (gaussianPDFReal_pos _ _ _ (by positivity))
  have hw := observationDensity_measurable σV σA (xV, xA)
  have hwn := observationDensity_nonneg σV σA
  have hw₁ : (sourceLaw true μP σP).withDensity (fun s =>
      ENNReal.ofReal (observationDensity σV σA s (xV, xA))) = ENNReal.ofReal k₁ • Q₁ := by
    simpa only [sourceLaw, observationDensity, ↓reduceIte] using
      weighted_common μP v₀ vV vA h₀ hV hA xV xA
  have hw₂ : (sourceLaw false μP σP).withDensity (fun s =>
      ENNReal.ofReal (observationDensity σV σA s (xV, xA))) = ENNReal.ofReal k₂ • Q₂ := by
    simpa only [sourceLaw, observationDensity, Bool.false_eq_true, ↓reduceIte] using
      weighted_separate μP v₀ vV vA h₀ hV hA xV xA
  have hn₁ := weighted_normalize (sourceLaw true μP σP) Q₁ _ hw
    (fun s => hwn s (xV, xA)) k₁ hk₁ hw₁
  have hn₂ := weighted_normalize (sourceLaw false μP σP) Q₂ _ hw
    (fun s => hwn s (xV, xA)) k₂ hk₂ hw₂
  have hL₁ : likelihood true μP σV σA σP (xV, xA) = k₁ := hn₁.1
  have hL₂ : likelihood false μP σV σA σP (xV, xA) = k₂ := hn₂.1
  have hP₁ : sourcePosterior true μP σV σA σP (xV, xA) = Q₁ := by
    simpa only [sourcePosterior, hL₁] using hn₁.2
  have hP₂ : sourcePosterior false μP σV σA σP (xV, xA) = Q₂ := by
    simpa only [sourcePosterior, hL₂] using hn₂.2
  have hmv : mV = (xV / σV ^ 2 + μP / σP ^ 2) / (1 / σV ^ 2 + 1 / σP ^ 2) := by
    simpa only [v₀, vV, vA, Real.coe_toNNReal _ (sq_nonneg _)] using
      normalMean_precision μP xV v₀ vV h₀ hV
  have hma : mA = (xA / σA ^ 2 + μP / σP ^ 2) / (1 / σA ^ 2 + 1 / σP ^ 2) := by
    simpa only [v₀, vV, vA, Real.coe_toNNReal _ (sq_nonneg _)] using
      normalMean_precision μP xA v₀ vA h₀ hA
  have hmf : mF = (xV / σV ^ 2 + xA / σA ^ 2 + μP / σP ^ 2) /
      (1 / σV ^ 2 + 1 / σA ^ 2 + 1 / σP ^ 2) := by
    simpa only [v₀, vV, vA, Real.coe_toNNReal _ (sq_nonneg _)] using
      commonMean_precision μP xV xA v₀ vV vA h₀ hV hA
  have hc₁ := gaussianDiagonal_moments mF vF
  have hc₂ := gaussianPair_moments mV mA vPV vPA
  refine ⟨?_, likelihood_separate μP σV σA σP hσV hσA hσP (xV, xA), ?_, ?_, ?_⟩
  · rw [hL₁]
    simpa only [v₀, vV, vA, Real.coe_toNNReal _ (sq_nonneg _)] using
      common_likelihood_closed μP xV xA v₀ vV vA h₀ hV hA
  · rwa [hL₁]
  · rwa [hL₂]
  · rw [hP₁, hP₂]
    exact ⟨hQ₁, hQ₂, hc₁.1, hc₁.2.1, hc₂.1, hc₂.2.1,
      hc₁.2.2.1.trans hmf, hc₁.2.2.2.1.trans hmf,
      hc₂.2.2.1.trans hmv, hc₂.2.2.2.1.trans hma,
      hc₁.2.2.2.2, hc₂.2.2.2.2⟩

/-- Bayesian causal inference for visual and auditory location measurements.
For positive sensory and prior standard deviations and `0 < pc < 1`, the common
source has law `N(μP, σP²)`, whereas separate sources are independent with this law.
Conditional measurements are independent Gaussians with variances `σV²` and `σA²`.
The integrated likelihoods have the stated closed forms; Bayes' rule gives the
common-cause probability, and each posterior mean is the probability-weighted
mixture of the fused and segregated estimates and minimizes posterior squared error.

The posterior is the explicit normalized-density version, so the formulas hold
at every measurement pair, without conditioning on a probability-zero singleton.
Probability normalization and integrability of the posterior means and squared
losses are conclusions, not extra assumptions.

Source: K. P. Körding, U. Beierholm, W. J. Ma, S. Quartz, J. B. Tenenbaum and
L. Shams, "Causal inference in multisensory perception", PLoS ONE 2(9) (2007),
e943, https://doi.org/10.1371/journal.pone.0000943. Results, "Causal Bayesian
inference" and Figure 1; Methods, "Generative model", "Estimating the probability
of a common cause" (Equations 1–6), and "Optimally estimating the position"
(Equations 7–12). Equations 4, 11 and 12 allow the general prior mean `μP`. -/
public theorem causal_inference_likelihoods_and_estimates
    (μP σV σA σP pc : ℝ) (hσV : 0 < σV) (hσA : 0 < σA) (hσP : 0 < σP)
    (hpc : 0 < pc) (hpc_one : pc < 1) (xV xA : ℝ) :
    let x := (xV, xA)
    let D := σV ^ 2 * σA ^ 2 + σV ^ 2 * σP ^ 2 + σA ^ 2 * σP ^ 2
    let L₁ := likelihood true μP σV σA σP x
    let L₂ := likelihood false μP σV σA σP x
    let P₁ := sourcePosterior true μP σV σA σP x
    let P₂ := sourcePosterior false μP σV σA σP x
    let P := jointPosterior μP σV σA σP pc x
    let q := (P {z | z.1 = true}).toReal
    let fused := (xV / σV ^ 2 + xA / σA ^ 2 + μP / σP ^ 2) /
      (1 / σV ^ 2 + 1 / σA ^ 2 + 1 / σP ^ 2)
    let separateV := (xV / σV ^ 2 + μP / σP ^ 2) / (1 / σV ^ 2 + 1 / σP ^ 2)
    let separateA := (xA / σA ^ 2 + μP / σP ^ 2) / (1 / σA ^ 2 + 1 / σP ^ 2)
    let meanV := ∫ z, z.2.1 ∂P
    let meanA := ∫ z, z.2.2 ∂P
    (∀ s, observationLaw σV σA s =
      volume.withDensity (fun y => ENNReal.ofReal (observationDensity σV σA s y))) ∧
    IsProbabilityMeasure (jointPrior μP σP pc) ∧
    ((jointPrior μP σP pc) {z | z.1 = true}).toReal = pc ∧
    L₁ = 1 / (2 * Real.pi * Real.sqrt D) *
      Real.exp (-((xV - xA) ^ 2 * σP ^ 2 + (xV - μP) ^ 2 * σA ^ 2 +
        (xA - μP) ^ 2 * σV ^ 2) / (2 * D)) ∧
    L₂ = gaussianPDFReal μP (σV ^ 2 + σP ^ 2).toNNReal xV *
      gaussianPDFReal μP (σA ^ 2 + σP ^ 2).toNNReal xA ∧
    0 < L₁ ∧ 0 < L₂ ∧
    q = pc * L₁ / (pc * L₁ + (1 - pc) * L₂) ∧
    IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧ IsProbabilityMeasure P ∧
    Integrable (fun s => s.1) P₁ ∧ Integrable (fun s => s.2) P₁ ∧
    Integrable (fun s => s.1) P₂ ∧ Integrable (fun s => s.2) P₂ ∧
    (∫ s, s.1 ∂P₁) = fused ∧ (∫ s, s.2 ∂P₁) = fused ∧
    (∫ s, s.1 ∂P₂) = separateV ∧ (∫ s, s.2 ∂P₂) = separateA ∧
    Integrable (fun z => z.2.1) P ∧ Integrable (fun z => z.2.2) P ∧
    meanV = q * fused + (1 - q) * separateV ∧
    meanA = q * fused + (1 - q) * separateA ∧
    (∀ t : ℝ, Integrable (fun z => (z.2.1 - t) ^ 2) P ∧
      Integrable (fun z => (z.2.2 - t) ^ 2) P) ∧
    (∀ t : ℝ, (∫ z, (z.2.1 - meanV) ^ 2 ∂P) ≤ ∫ z, (z.2.1 - t) ^ 2 ∂P) ∧
    (∀ t : ℝ, (∫ z, (z.2.2 - meanA) ^ 2 ∂P) ≤ ∫ z, (z.2.2 - t) ^ 2 ∂P)
    := by
  dsimp only
  obtain ⟨hL₁, hL₂, hpL₁, hpL₂, hP₁, hP₂, hi₁V, hi₁A, hi₂V, hi₂A,
    hm₁V, hm₁A, hm₂V, hm₂A, hsq₁, hsq₂⟩ :=
      fixed_posteriors μP σV σA σP hσV hσA hσP xV xA
  obtain ⟨hq, hP, hiV, hiA, hmV, hmA, hsq, hminV, hminA⟩ :=
    joint_posterior_data μP σV σA σP pc (xV, xA) hpc hpc_one hpL₁ hpL₂
      hP₁ hP₂ hi₁V hi₁A hi₂V hi₂A hsq₁ hsq₂
  exact ⟨observationLaw_density σV σA hσV hσA,
    jointPrior_probability μP σP pc hpc hpc_one, jointPrior_common μP σP pc hpc,
    hL₁, hL₂, hpL₁, hpL₂, hq, hP₁, hP₂, hP, hi₁V, hi₁A, hi₂V, hi₂A,
    hm₁V, hm₁A, hm₂V, hm₂A, hiV, hiA,
    by simpa only [hm₁V, hm₂V] using hmV,
    by simpa only [hm₁A, hm₂A] using hmA, hsq, hminV, hminA⟩

end WantedExt.Biology.MultisensoryCausalInferenceWanted
