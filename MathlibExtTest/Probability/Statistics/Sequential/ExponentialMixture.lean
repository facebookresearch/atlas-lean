/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.ExponentialMixture
public import MathlibExt.Probability.Statistics.Sequential.Ville

/-!
# Tests for exponential mixtures of conditionally sub-Gaussian increments

* A Dirac mixing measure at `a` gives the single exponential `exp (a s - a² v / 2)`.
* The mixture is nonnegative and starts at `1` along the partial sums.
* The hypotheses are satisfiable: zero increments are conditionally `1`-sub-Gaussian, and the
  deterministic process `n ↦ ∫ exp (-λ² n / 2) dH(λ)` is then a supermartingale.
* Along conditionally `1`-sub-Gaussian increments, the expected value of the mixture is at most
  `1` at every time, and Ville's maximal inequality (`Supermartingale.ville_maximal_ineq`)
  gives `a · P(∃ n, a ≤ M_n) ≤ 1` for every `a > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal

namespace MathlibExtTest.Probability.Statistics.Sequential.ExponentialMixture

/-- A Dirac mixing measure at `a` gives the single exponential `exp (a s - a² v / 2)`. -/
example (a v s : ℝ) : expTiltMixture (Measure.dirac a) v s = exp (a * s - a ^ 2 * v / 2) := by
  simp [expTiltMixture]

/-- The mixture is nonnegative. -/
example (H : Measure ℝ) (v s : ℝ) : 0 ≤ expTiltMixture H v s := expTiltMixture_nonneg H v s

/-- Along the partial sums, the mixture starts at `1`. -/
example (H : Measure ℝ) [IsProbabilityMeasure H] {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    expTiltMixture H (0 : ℕ) (∑ i ∈ range 0, X (i + 1) ω) = 1 := by
  simp

section Process

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}

/-- Zero increments are conditionally `1`-sub-Gaussian. -/
theorem hasCondSubgaussianMGF_zero_one {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    HasCondSubgaussianMGF m hm (fun _ ↦ 0) 1 μ :=
  Kernel.HasSubgaussianMGF.mk (fun t ↦ by simp [condExpKernel_comp_trim])
    (ae_of_all _ fun ω' t ↦ by
      have h1 : (1 : ℝ) ≤ exp (((1 : ℝ≥0) : ℝ) * t ^ 2 / 2) := one_le_exp (by positivity)
      simpa [mgf] using h1)

/-- With zero increments, the deterministic process `n ↦ ∫ exp (-λ² n / 2) dH(λ)` is a
supermartingale. -/
example (H : Measure ℝ) [IsProbabilityMeasure H] :
    Supermartingale (fun (n : ℕ) (_ : Ω) ↦ expTiltMixture H n 0) ℱ μ := by
  simpa using supermartingale_expTiltMixture (μ := μ) (ℱ := ℱ) (X := fun _ _ ↦ 0) H
    (fun _ ↦ stronglyMeasurable_const) fun i ↦ hasCondSubgaussianMGF_zero_one (ℱ.le i)

variable {X : ℕ → Ω → ℝ} (H : Measure ℝ) [IsProbabilityMeasure H]
  (hX : StronglyAdapted ℱ X) (hSG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) 1 μ)
include hX hSG

/-- The expected value of the mixture is at most `1` at every time. -/
example (n : ℕ) : ∫ ω, expTiltMixture H n (∑ i ∈ range n, X (i + 1) ω) ∂μ ≤ 1 := by
  have h := (supermartingale_expTiltMixture H hX hSG).setIntegral_le (Nat.zero_le n)
    (s := Set.univ) MeasurableSet.univ
  simpa using h

/-- Ville's maximal inequality for the mixture: `a · P(∃ n, a ≤ M_n) ≤ 1` for `a > 0`. -/
example {a : ℝ} (ha : 0 < a) :
    a * μ.real {ω | ∃ n : ℕ, a ≤ expTiltMixture H n (∑ i ∈ range n, X (i + 1) ω)} ≤ 1 := by
  have h := (supermartingale_expTiltMixture H hX hSG).ville_maximal_ineq
    (fun _ _ ↦ expTiltMixture_nonneg _ _ _) ha
  simpa using h

end Process

end MathlibExtTest.Probability.Statistics.Sequential.ExponentialMixture
