/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.PairedABTest
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation

/-!
# A concrete paired A/B model for the sequential-test tests

Round `i` of the experiment is a pair `ω i = (A i, B i)` of observations of the two variants.
The rounds are independent with a common law `ν` on `ℝ × ℝ`, so the sample space is `ℕ → ℝ × ℝ`
with the product measure `Measure.infinitePi (fun _ ↦ ν)`, and `roundsFiltration` is the natural
filtration of the rounds. When `ν` is supported on the unit square, the paired contrasts
`A (i + 1) - B (i + 1)` fluctuate around their mean `∫ (x.1 - x.2) dν`, the two observations of a
pair may be dependent, and the centred contrasts are conditionally sub-Gaussian with variance
proxy `1` (`hasCondSubgaussianMGF_centred`). `coinPairs` is a concrete law of this kind under
the null: a fair coin chooses which of the two variants converts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics
open scoped NNReal ENNReal

namespace MathlibExtTest.PairedModel

/-- The natural filtration of the rounds `ω 0, ω 1, …`. -/
noncomputable def roundsFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ × ℝ)) :=
  Filtration.natural (fun i (ω : ℕ → ℝ × ℝ) ↦ ω i)
    (fun i ↦ (measurable_pi_apply i).stronglyMeasurable)

/-- The first observations `(ω i).1` are adapted to the rounds. -/
theorem stronglyAdapted_fst : StronglyAdapted roundsFiltration (fun i (ω : ℕ → ℝ × ℝ) ↦ (ω i).1) :=
  fun i ↦ (Filtration.stronglyAdapted_natural
    (fun i ↦ (measurable_pi_apply i).stronglyMeasurable) i).fst

/-- The second observations `(ω i).2` are adapted to the rounds. -/
theorem stronglyAdapted_snd : StronglyAdapted roundsFiltration (fun i (ω : ℕ → ℝ × ℝ) ↦ (ω i).2) :=
  fun i ↦ (Filtration.stronglyAdapted_natural
    (fun i ↦ (measurable_pi_apply i).stronglyMeasurable) i).snd

variable (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- The contrasts centred at the mean contrast of `ν` are adapted to the rounds. -/
theorem stronglyAdapted_centred :
    StronglyAdapted roundsFiltration
      (fun i (ω : ℕ → ℝ × ℝ) ↦ (ω i).1 - (ω i).2 - ∫ x, (x.1 - x.2) ∂ν) :=
  fun i ↦ ((stronglyAdapted_fst i).sub (stronglyAdapted_snd i)).sub stronglyMeasurable_const

/-- Under a law supported on the unit square, every round lies in the unit square. -/
theorem ae_mem_unitSquare (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν), ω j ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  have h : ∀ᵐ y ∂((Measure.infinitePi fun _ : ℕ ↦ ν).map fun ω ↦ ω j),
      y ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [Measure.infinitePi_map_eval _ j]
    exact hν
  exact ae_of_ae_map (measurable_pi_apply j).aemeasurable h

/-- Given the past rounds, the next contrast has conditional mean `∫ (x.1 - x.2) dν`. -/
theorem condExp_contrast (i : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν)[fun ω ↦ (ω (i + 1)).1 - (ω (i + 1)).2 | roundsFiltration i]
      =ᵐ[Measure.infinitePi fun _ : ℕ ↦ ν] fun _ ↦ ∫ x, (x.1 - x.2) ∂ν := by
  have hcoord : ∀ i, StronglyMeasurable (fun ω : ℕ → ℝ × ℝ ↦ ω i) :=
    fun i ↦ (measurable_pi_apply i).stronglyMeasurable
  have hindep : iIndepFun (fun i (ω : ℕ → ℝ × ℝ) ↦ ω i) (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    iIndepFun_infinitePi (P := fun _ ↦ ν) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hind := hindep.indep_comap_natural_of_lt hcoord (Nat.lt_succ_self i)
  have hf : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ ↦ ω (i + 1))
      inferInstance] (fun ω : ℕ → ℝ × ℝ ↦ (ω (i + 1)).1 - (ω (i + 1)).2) :=
    ((continuous_fst.sub continuous_snd).measurable.comp
      (comap_measurable (fun ω : ℕ → ℝ × ℝ ↦ ω (i + 1)))).stronglyMeasurable
  have hint : ∫ ω, ((ω (i + 1)).1 - (ω (i + 1)).2) ∂(Measure.infinitePi fun _ : ℕ ↦ ν)
      = ∫ x, (x.1 - x.2) ∂ν := by
    have h := integral_map (μ := Measure.infinitePi fun _ : ℕ ↦ ν)
      (measurable_pi_apply (i + 1)).aemeasurable (f := fun x : ℝ × ℝ ↦ x.1 - x.2)
      (continuous_fst.sub continuous_snd).aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at h
    exact h.symm
  refine (condExp_indep_eq (measurable_pi_apply (i + 1)).comap_le
    (Filtration.le _ i) hf hind).trans ?_
  exact Filter.Eventually.of_forall fun _ ↦ hint

/-- Under a law supported on the unit square, the contrasts centred at their mean are
conditionally sub-Gaussian with variance proxy `1`. -/
theorem hasCondSubgaussianMGF_centred
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    HasCondSubgaussianMGF (roundsFiltration i) (roundsFiltration.le i)
      (fun ω : ℕ → ℝ × ℝ ↦ (ω (i + 1)).1 - (ω (i + 1)).2 - ∫ x, (x.1 - x.2) ∂ν) 1
      (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  hasCondSubgaussianMGF_pairedContrast_of_mem_Icc stronglyAdapted_fst stronglyAdapted_snd
    (fun i ↦ by filter_upwards [ae_mem_unitSquare ν hν (i + 1)] with ω hω using hω.1)
    (fun i ↦ by filter_upwards [ae_mem_unitSquare ν hν (i + 1)] with ω hω using hω.2)
    (condExp_contrast ν) i

/-- A fair coin chooses which variant converts: the pair is `(1, 0)` or `(0, 1)`, each with
probability `1 / 2`, so both variants convert with probability `1 / 2`. -/
noncomputable def coinPairs : Measure (ℝ × ℝ) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac ((1 : ℝ), (0 : ℝ)) + Measure.dirac ((0 : ℝ), (1 : ℝ)))

instance isProbabilityMeasure_coinPairs : IsProbabilityMeasure coinPairs := by
  constructor
  rw [coinPairs, smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- The coin pairs lie in the unit square. -/
theorem coinPairs_ae_mem : ∀ᵐ x ∂coinPairs, x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  refine Measure.ae_smul_measure ?_ _
  rw [ae_add_measure_iff]
  refine ⟨?_, ?_⟩ <;>
    exact (ae_dirac_iff (measurableSet_Icc.prod measurableSet_Icc)).2 (by norm_num)

/-- Under the coin pairs both variants have the same conversion rate: the mean contrast is
`0`. -/
theorem integral_contrast_coinPairs : ∫ x, (x.1 - x.2) ∂coinPairs = 0 := by
  rw [coinPairs, integral_smul_measure, integral_add_measure, integral_dirac, integral_dirac]
  · norm_num
  all_goals exact integrable_dirac (by simp)

/-- Under the coin pairs the contrasts are conditionally sub-Gaussian with variance proxy `1`,
centred at `0`. -/
theorem hasCondSubgaussianMGF_coinPairs (i : ℕ) :
    HasCondSubgaussianMGF (roundsFiltration i) (roundsFiltration.le i)
      (fun ω : ℕ → ℝ × ℝ ↦ (ω (i + 1)).1 - (ω (i + 1)).2) 1
      (Measure.infinitePi fun _ : ℕ ↦ coinPairs) := by
  have h := hasCondSubgaussianMGF_centred coinPairs coinPairs_ae_mem i
  simpa only [integral_contrast_coinPairs, sub_zero] using h

end MathlibExtTest.PairedModel
