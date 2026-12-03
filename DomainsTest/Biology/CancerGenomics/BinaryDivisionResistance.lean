/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.BinaryDivisionResistance
import MathlibExt.Probability.CanonicalMarkovChain
import Mathlib.Tactic.NormNum

/-!
# Tests for the binary-division mutation branching process

The fixtures take one resistant type (`m = 1`) with `α_(0,0) = α_(0,1) = 1/2`, and the canonical
chain on path space started from one type-`0` cell.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open MathlibExt.Probability.MarkovChainChapmanKolmogorov
open MathlibExt.Probability.MarkovChainConstruction
open Domains.Biology.CancerGenomics.BinaryDivisionResistance

namespace DomainsTest.Biology.CancerGenomics.BinaryDivisionResistance

-- The outcome probabilities `α_(0,0) = α_(0,1) = 1/2` of a type-`0` cell, with `m = 1`.
noncomputable def alphaHalf : Fin 2 → ℝ := ![1 / 2, 1 / 2]

-- `alphaHalf` is nonnegative.
theorem alphaHalf_nonneg : ∀ q, 0 ≤ alphaHalf q := by
  intro q
  fin_cases q <;> norm_num [alphaHalf]

-- `alphaHalf` sums to one.
theorem alphaHalf_sum : ∑ q, alphaHalf q = 1 := by
  norm_num [alphaHalf, Fin.sum_univ_two]

-- The one-generation kernel of the fixture.
noncomputable abbrev kernelHalf : Kernel (Fin 2 → ℕ) (Fin 2 → ℕ) :=
  transitionKernel alphaHalf alphaHalf_nonneg alphaHalf_sum

-- The canonical chain of the fixture, started from one type-`0` cell.
noncomputable abbrev chainHalf : Measure (ℕ → Fin 2 → ℕ) :=
  markovChainMeasure kernelHalf (Measure.dirac (Pi.single 0 1))

-- The canonical chain starts from one type-`0` cell almost surely.
theorem chainHalf_start : ∀ᵐ ω ∂chainHalf, ω 0 = Pi.single 0 1 := by
  have h : ∀ᵐ x ∂chainHalf.map (fun ω ↦ ω 0), x = Pi.single 0 1 := by
    rw [markovChainMeasure_initial_distribution]
    exact (ae_dirac_iff (measurableSet_singleton _)).mpr rfl
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h

/-- From one type-`0` cell, with probability `1/2` both daughters are type `0`: the next state is
`(2, 0)`. -/
example : kernelHalf (Pi.single 0 1) {![2, 0]} = ENNReal.ofReal (1 / 2) := by
  have h := transitionKernel_apply_update (hα₀ := alphaHalf_nonneg) (hα₁ := alphaHalf_sum)
    (Pi.single 0 1) ![1, 0]
  rw [show (![1, 0] + 2 • Pi.single 0 1 - Pi.single 0 1 * Pi.single 0 1 : Fin 2 → ℕ) = ![2, 0] by
    funext i; fin_cases i <;> rfl] at h
  rw [h, multinomial_apply]
  norm_num [multinomialReal, Nat.multinomial, Fin.sum_univ_succ, Fin.prod_univ_succ, alphaHalf]

/-- From one type-`0` cell, with probability `1/2` one daughter is resistant: the next state is
`(1, 1)`. -/
example : kernelHalf (Pi.single 0 1) {![1, 1]} = ENNReal.ofReal (1 / 2) := by
  have h := transitionKernel_apply_update (hα₀ := alphaHalf_nonneg) (hα₁ := alphaHalf_sum)
    (Pi.single 0 1) ![0, 1]
  rw [show (![0, 1] + 2 • Pi.single 0 1 - Pi.single 0 1 * Pi.single 0 1 : Fin 2 → ℕ) = ![1, 1] by
    funext i; fin_cases i <;> rfl] at h
  rw [h, multinomial_apply]
  norm_num [multinomialReal, Nat.multinomial, Fin.sum_univ_succ, Fin.prod_univ_succ, alphaHalf]

/-- From two type-`0` cells, with probability `2 · (1/2) · (1/2) = 1/2` exactly one of them makes
a resistant daughter: the next state is `(3, 1)`. -/
example : kernelHalf ![2, 0] {![3, 1]} = ENNReal.ofReal (1 / 2) := by
  have h := transitionKernel_apply_update (hα₀ := alphaHalf_nonneg) (hα₁ := alphaHalf_sum)
    ![2, 0] ![1, 1]
  rw [show (![1, 1] + 2 • ![2, 0] - Pi.single 0 1 * ![2, 0] : Fin 2 → ℕ) = ![3, 1] by
    funext i; fin_cases i <;> rfl] at h
  rw [h, multinomial_apply]
  norm_num [multinomialReal, Nat.multinomial, Fin.sum_univ_succ, Fin.prod_univ_succ, alphaHalf,
    Nat.factorial]

/-- Non-vacuity of `expected_counts`: the canonical chain satisfies its hypotheses. -/
example : IsMarkovChain (fun n (ω : ℕ → Fin 2 → ℕ) ↦ ω n) Filtration.piLE kernelHalf chainHalf ∧
    ∀ᵐ ω ∂chainHalf, ω 0 = Pi.single 0 1 :=
  ⟨isMarkovChain_markovChainMeasure _ _, chainHalf_start⟩

/-- At `t = 2` the canonical chain has `E π₀(2) = (3/2)^2 = 9/4` and
`E π₁(2) = (1/2)(3/2) + 2 · (1/2) = 7/4`. -/
example : ∫ ω, (ω 2 0 : ℝ) ∂chainHalf = 9 / 4 ∧ ∫ ω, (ω 2 1 : ℝ) ∂chainHalf = 7 / 4 := by
  have hMC := isMarkovChain_markovChainMeasure kernelHalf (Measure.dirac (Pi.single 0 1))
  obtain ⟨-, h0, -⟩ := expected_counts alphaHalf_nonneg alphaHalf_sum hMC chainHalf_start 2
  obtain ⟨-, -, h1⟩ := expected_counts alphaHalf_nonneg alphaHalf_sum hMC chainHalf_start 1
  refine ⟨?_, ?_⟩
  · rw [h0]
    norm_num [alphaHalf]
  · rw [h1 1 (by decide)]
    norm_num [alphaHalf, Finset.sum_range_succ]

/-- The closed form agrees: `E π₁(2) = α_(0,1) (2^2 - (3/2)^2) / (1 - α_(0,0)) = 7/4`, and the
resistant count grows like `2^t`: `E π₁(t) / 2^t → α_(0,1) / (1 - α_(0,0)) = 1`. -/
example : ∫ ω, (ω 2 1 : ℝ) ∂chainHalf = 7 / 4 ∧
    Tendsto (fun t ↦ (∫ ω, (ω t 1 : ℝ) ∂chainHalf) / 2 ^ t) atTop (𝓝 1) := by
  have hMC := isMarkovChain_markovChainMeasure kernelHalf (Measure.dirac (Pi.single 0 1))
  have hα : alphaHalf 0 < 1 := by norm_num [alphaHalf]
  refine ⟨?_, ?_⟩
  · rw [integral_resistant_eq hMC chainHalf_start hα (q := 1) (by decide) 2]
    norm_num [alphaHalf]
  · have h := tendsto_integral_resistant_div_two_pow hMC chainHalf_start hα (q := 1) (by decide)
    norm_num [alphaHalf] at h
    exact h

/-- With no resistant types (`m = 0`, `α_(0,0) = 1`) every cell stays sensitive and the expected
population doubles each generation: `E π₀(t) = 2^t`. -/
example (t : ℕ) :
    ∫ ω, (ω t 0 : ℝ) ∂markovChainMeasure (transitionKernel (m := 0) ![1] (by simp) (by simp))
      (Measure.dirac (Pi.single 0 1)) = 2 ^ t := by
  have hstart : ∀ᵐ ω ∂markovChainMeasure (transitionKernel (m := 0) ![1] (by simp) (by simp))
      (Measure.dirac (Pi.single 0 1)), ω 0 = Pi.single 0 1 := by
    have h : ∀ᵐ x ∂(markovChainMeasure (transitionKernel (m := 0) ![1] (by simp) (by simp))
        (Measure.dirac (Pi.single 0 1))).map (fun ω ↦ ω 0), x = Pi.single 0 1 := by
      rw [markovChainMeasure_initial_distribution]
      exact (ae_dirac_iff (measurableSet_singleton _)).mpr rfl
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h
  rw [(expected_counts _ _ (isMarkovChain_markovChainMeasure _ _) hstart t).2.1]
  norm_num

end DomainsTest.Biology.CancerGenomics.BinaryDivisionResistance
