/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonPointProcess

@[expose] public section

open Function MeasureTheory ProbabilityTheory Set MathlibExt.Probability.PoissonPointProcess
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.Process.PoissonPointProcess

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]

/-! ### Non-vacuity: the construction is a probability measure for any finite intensity -/

example : IsProbabilityMeasure (poissonPointProcess μ) := inferInstance

/-- A concrete intensity: two atoms on `Bool` with masses `1` and `2`. -/
noncomputable def boolIntensity : Measure Bool :=
  Measure.dirac true + 2 • Measure.dirac false

instance : IsFiniteMeasure boolIntensity := by
  unfold boolIntensity; infer_instance

example : IsProbabilityMeasure (poissonPointProcess boolIntensity) := inferInstance

/-! ### Counts -/

/-- The total number of points has the Poisson law of mean `μ(E)`. -/
example : (poissonPointProcess μ).map (fun η => η univ) =
    (poissonMeasure (μ univ).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞) :=
  map_apply_eq_poissonMeasure μ MeasurableSet.univ

/-- On `Bool`, the counts at `true` and at `false` are independent Poisson variables. -/
example : (poissonPointProcess boolIntensity).map (fun η b => η {b}) =
    Measure.pi fun b => (poissonMeasure (boolIntensity {b}).toNNReal).map
      (Nat.cast : ℕ → ℝ≥0∞) :=
  map_apply_pi _ _ (fun _ => measurableSet_singleton _)
    (fun _ _ h => Set.disjoint_singleton.2 h)

/-! ### Campbell, Laplace and Mecke on simple functionals -/

/-- Campbell with `f = 1`: the mean number of points is `μ(E)`. -/
example : ∫⁻ η, η univ ∂(poissonPointProcess μ) = μ univ := by
  simpa using lintegral_lintegral μ (f := fun _ => 1) measurable_const

/-- Laplace functional at `f = 0` (boundary): both sides equal `1`. -/
example : ∫ η, Real.exp (-(∫⁻ _, ((0 : ℝ≥0) : ℝ≥0∞) ∂η).toReal) ∂(poissonPointProcess μ) =
    1 := by
  rw [integral_exp_neg μ (f := fun _ => 0) measurable_const]
  simp

/-- Mecke with `h(x, η) = η(E)` gives the second moment of the total count,
`E η(E)² = μ(E) (μ(E) + 1)`, the Poisson value. -/
example : ∫⁻ η, η univ * η univ ∂(poissonPointProcess μ) = μ univ * (μ univ + 1) := by
  have hh : Measurable (Function.uncurry fun (_ : E) (η : Measure E) => η univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp measurable_snd
  have hm := lintegral_lintegral_mecke μ hh
  have hmean : ∫⁻ η, η univ ∂(poissonPointProcess μ) = μ univ := by
    simpa using lintegral_lintegral μ (f := fun _ => 1) measurable_const
  simp only [lintegral_const, add_apply, Measure.dirac_apply_of_mem (mem_univ _)] at hm
  rw [hm, lintegral_add_right _ measurable_const, hmean, lintegral_const,
    measure_univ (μ := poissonPointProcess μ), mul_one, mul_comm]

/-- Campbell for a signed bounded function: with `f true = 1`, `f false = -1` and intensity
`δ_true + 2 δ_false`, the pairing is integrable and `E ∫ f dη = 1 - 2 = -1`. -/
example : Integrable (fun η : Measure Bool => ∫ b, (if b then (1 : ℝ) else -1) ∂η)
      (poissonPointProcess boolIntensity) ∧
    ∫ η, ∫ b, (if b then (1 : ℝ) else -1) ∂η ∂(poissonPointProcess boolIntensity) = -1 := by
  have hf : Measurable fun b : Bool => if b then (1 : ℝ) else -1 := measurable_of_countable _
  have hC : ∀ b : Bool, |(if b then (1 : ℝ) else -1)| ≤ 1 := fun b => by cases b <;> simp
  refine ⟨integrable_integral boolIntensity hf hC, ?_⟩
  rw [integral_integral boolIntensity hf hC, boolIntensity, two_smul,
    integral_add_measure .of_finite (.of_finite (μ := Measure.dirac false + Measure.dirac false)),
    integral_add_measure .of_finite .of_finite, integral_dirac, integral_dirac]
  norm_num

/-! ### Mapping -/

/-- Forgetting positions maps the process to the Poisson process on a point with mass `μ(E)`. -/
example : (poissonPointProcess μ).map (fun η => η.map (fun _ => ())) =
    poissonPointProcess (μ.map fun _ => ()) :=
  map_map μ measurable_const

/-! ### Restriction -/

/-- Restricting to the two singleton sets of `Bool` gives independent processes. -/
example : (poissonPointProcess boolIntensity).map (fun η b => η.restrict {b}) =
    Measure.pi fun b => poissonPointProcess (boolIntensity.restrict {b}) :=
  map_restrict_pi boolIntensity (fun b => {b}) (fun _ => measurableSet_singleton _)
    (fun _ _ h => Set.disjoint_singleton.2 h)

/-- For two empty restrictions the joint law is concentrated at the zero configuration. -/
example : (Measure.pi fun _ : Bool => poissonPointProcess (0 : Measure Bool)) =
    Measure.dirac (fun _ : Bool => (0 : Measure Bool)) := by
  simpa using (map_restrict_pi boolIntensity (fun _ : Bool => (∅ : Set Bool))
    (fun _ => MeasurableSet.empty) (fun _ _ _ => by simp)).symm

end MathlibExtTest.Probability.Process.PoissonPointProcess
