/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.Sequential.NormalMixtureBoundary
public import MathlibExtTest.Probability.Statistics.Sequential.ExponentialMixture

/-!
# Tests for the two-sided normal mixture boundary

The boundary at `n = 1` for `ρ = 1` and `α = 1 / 2`, the mixture at intrinsic time `0` and value
`0`, the crossing equivalence at these parameters, the positive boundary that a noise-free sum
never reaches, the degenerate level `α = 1` at time `0`, and the shrinking width. For processes:
the crossing bound and the coverage for any conditionally `1`-sub-Gaussian increments, the
noise-free process `X_i = m`, whose intervals all contain `m`, and the diameter of the interval
at `n = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open MathlibExtTest.Probability.Statistics.Sequential.ExponentialMixture
open scoped NNReal Topology

namespace MathlibExtTest.NormalMixtureBoundary

/-- At `n = 1`, `ρ = 1` and `α = 1 / 2`: `u(1) = √(2 log 8)`. -/
example : normalMixtureBoundary 1 (1 / 2) 1 = √(2 * log 8) := by
  norm_num [normalMixtureBoundary]

/-- The mixture at intrinsic time `0` and value `0` is `1`, for every precision. -/
example {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∫ l, exp (l * 0 - l ^ 2 * 0 / 2) ∂(gaussianReal 0 ρ⁻¹) = 1 := by
  rw [integral_exp_mul_sub_sq_mul_div_two_gaussianReal hρ le_rfl]
  have hρr : (ρ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hρ).ne'
  simp [hρr]

/-- The crossing equivalence at `ρ = 1`, `α = 1 / 2` and `v = 1`. -/
example (s : ℝ) :
    (1 / 2 : ℝ)⁻¹ ≤ √((1 : ℝ≥0) / (1 + (1 : ℝ≥0))) * exp (s ^ 2 / (2 * (1 + (1 : ℝ≥0)))) ↔
      normalMixtureBoundary 1 (1 / 2) 1 ≤ |s| :=
  inv_le_normalMixture_iff one_pos (by norm_num) zero_le_one s

/-- A noise-free sum, identically `0`, never reaches the boundary when `0 < α < 1`. -/
example {ρ : ℝ≥0} (hρ : 0 < ρ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (n : ℕ) :
    |(0 : ℝ)| < normalMixtureBoundary ρ α n := by
  simpa using normalMixtureBoundary_pos hρ hα₀ hα₁ (Nat.cast_nonneg n)

/-- At the degenerate level `α = 1` the boundary vanishes at time `0`. -/
example (ρ : ℝ≥0) : normalMixtureBoundary ρ 1 0 = 0 := by
  rcases eq_or_ne (ρ : ℝ) 0 with h | h
  · simp [normalMixtureBoundary, h]
  · simp [normalMixtureBoundary, div_self h]

/-- The full width `2 u(n) / n` tends to `0` for `ρ = 1` and `α = 1 / 2`. -/
example : Tendsto (fun n : ℕ => 2 * normalMixtureBoundary 1 (1 / 2) n / n) atTop (𝓝 0) :=
  tendsto_two_mul_normalMixtureBoundary_div one_pos (by norm_num)

section Process

variable {Ω : Type*} {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}

/-- The crossing bound for any conditionally `1`-sub-Gaussian increments, at `ρ = 1` and
`α = 1 / 20`. -/
example {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (hSG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) 1 μ) :
    μ.real {ω | ∃ n : ℕ, 1 ≤ n ∧
      normalMixtureBoundary 1 (1 / 20) n ≤ |∑ i ∈ Finset.range n, X (i + 1) ω|} ≤ 1 / 20 :=
  measureReal_exists_normalMixtureBoundary_le_abs_sum_le hX hSG one_pos (by norm_num)

/-- The noise-free process `X_i = m`: every interval with `n ≥ 1` contains `m` when
`0 < α < 1`. -/
example {ρ : ℝ≥0} (hρ : 0 < ρ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (m : ℝ) {n : ℕ}
    (hn : 1 ≤ n) : m ∈ normalMixtureInterval ρ α (fun _ ↦ m) n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : 0 < normalMixtureBoundary ρ α n / n :=
    div_pos (normalMixtureBoundary_pos hρ hα₀ hα₁ (Nat.cast_nonneg n)) hn'
  simp only [normalMixtureInterval, Set.mem_Ioo, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_div_cancel_left₀ m hn'.ne']
  constructor <;> linarith

/-- The coverage for the noise-free process `X_i = m`, whose centred increments are `0`. -/
example {ρ : ℝ≥0} (hρ : 0 < ρ) {α : ℝ} (hα : 0 < α) (m : ℝ) :
    1 - α ≤ μ.real {_ω : Ω | ∀ n : ℕ, 1 ≤ n → m ∈ normalMixtureInterval ρ α (fun _ ↦ m) n} :=
  le_measureReal_forall_mem_normalMixtureInterval (μ := μ) (X := fun _ _ ↦ m) m
    (stronglyAdapted_const ℱ m)
    (fun i ↦ by simpa using hasCondSubgaussianMGF_zero_one (μ := μ) (ℱ.le i)) hρ hα

end Process

/-- The interval at `n = 1`, `ρ = 1` and `α = 1 / 2` has diameter `2 √(2 log 8)`. -/
example (x : ℕ → ℝ) : Metric.diam (normalMixtureInterval 1 (1 / 2) x 1) = 2 * √(2 * log 8) := by
  rw [diam_normalMixtureInterval]
  norm_num [normalMixtureBoundary]

end MathlibExtTest.NormalMixtureBoundary
