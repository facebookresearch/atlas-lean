/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.Sequential.NormalMixtureBoundary
public import MathlibExt.Probability.Statistics.Sequential.PairedGaussianContrast
public import MathlibExtTest.Probability.Statistics.Sequential.ExponentialMixture

/-!
# Tests for the two-sided normal mixture boundary

Each public declaration is tested at concrete parameters, mostly `ρ = 1` and `α = 1 / 2`, where
`u(1) = √(2 log 8)`:

* the mixture integral at `v = 1`, `s = 2` and at `v = s = 0`;
* the crossing equivalence at the endpoint `s = u(1)`, which crosses (closed convention), and at
  `s = 0`, which does not;
* the open interval at `n = 1`: its endpoints, and its left endpoint, which it does not contain;
* the crossing probability and the simultaneous coverage for the standardized differences of
  independent normal pairs, a nondegenerate process with standard normal increments;
* the diameter at `n = 1` and `n = 0`, and the limits of the width and of the diameter.

Degenerate cases (a noise-free process, the level `α = 1`) are tested in addition.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open MathlibExtTest.Probability.Statistics.Sequential.ExponentialMixture
open scoped NNReal Topology

namespace MathlibExtTest.NormalMixtureBoundary

/-! ### The boundary and the mixture -/

/-- At `ρ = 1` and `α = 1 / 2`: `u(1) = √(2 log 8)`. -/
private theorem normalMixtureBoundary_one_half_one :
    normalMixtureBoundary 1 (1 / 2) 1 = √(2 * log 8) := by
  norm_num [normalMixtureBoundary]

/-- Degenerate level `α = 1`: the boundary vanishes at time `0`. -/
example (ρ : ℝ≥0) : normalMixtureBoundary ρ 1 0 = 0 := by
  rcases eq_or_ne (ρ : ℝ) 0 with h | h
  · simp [normalMixtureBoundary, h]
  · simp [normalMixtureBoundary, div_self h]

/-- The mixture integral at `ρ = 1`, `v = 1`, `s = 2`: `√(1 / 2) · e`. -/
example :
    ∫ l, exp (l * 2 - l ^ 2 * 1 / 2) ∂(gaussianReal 0 (1 : ℝ≥0)⁻¹) = √(1 / 2) * exp 1 := by
  rw [integral_exp_mul_sub_sq_mul_div_two_gaussianReal (ρ := 1) one_pos zero_le_one 2]
  norm_num

/-- The mixture at intrinsic time `0` and value `0` is `1`, for every precision. -/
example {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∫ l, exp (l * 0 - l ^ 2 * 0 / 2) ∂(gaussianReal 0 ρ⁻¹) = 1 := by
  rw [integral_exp_mul_sub_sq_mul_div_two_gaussianReal hρ le_rfl]
  have hρr : (ρ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hρ).ne'
  simp [hρr]

/-! ### The crossing equivalence -/

/-- At the endpoint `s = u(1)` (`ρ = 1`, `α = 1 / 2`, `v = 1`), the mixture reaches `1 / α`: the
boundary itself counts as a crossing. -/
example :
    (1 / 2 : ℝ)⁻¹ ≤ √((1 : ℝ≥0) / (1 + (1 : ℝ≥0))) *
      exp (normalMixtureBoundary 1 (1 / 2) 1 ^ 2 / (2 * (1 + (1 : ℝ≥0)))) :=
  (inv_le_normalMixture_iff (ρ := 1) one_pos (α := 1 / 2) (by norm_num) (v := 1) zero_le_one
    (normalMixtureBoundary 1 (1 / 2) 1)).2 (le_abs_self _)

/-- At `s = 0` (`ρ = 1`, `α = 1 / 2`, `v = 1`), the mixture stays below `1 / α`. -/
example :
    ¬ (1 / 2 : ℝ)⁻¹ ≤ √((1 : ℝ≥0) / (1 + (1 : ℝ≥0))) * exp (0 ^ 2 / (2 * (1 + (1 : ℝ≥0)))) := by
  rw [inv_le_normalMixture_iff (ρ := 1) one_pos (α := 1 / 2) (by norm_num) (v := 1) zero_le_one 0,
    abs_zero, not_le]
  exact normalMixtureBoundary_pos one_pos (by norm_num) (by norm_num) zero_le_one

/-! ### Positivity -/

/-- At `ρ = 1`, `α = 1 / 2` and `v = 1`: `0 < √(2 log 8)`. -/
example : 0 < √(2 * log 8) := by
  have h := normalMixtureBoundary_pos (ρ := 1) one_pos (α := 1 / 2) (by norm_num) (by norm_num)
    (v := 1) zero_le_one
  rwa [normalMixtureBoundary_one_half_one] at h

/-- A noise-free sum, identically `0`, never reaches the boundary when `0 < α < 1`. -/
example {ρ : ℝ≥0} (hρ : 0 < ρ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (n : ℕ) :
    |(0 : ℝ)| < normalMixtureBoundary ρ α n := by
  simpa using normalMixtureBoundary_pos hρ hα₀ hα₁ (Nat.cast_nonneg n)

/-! ### The width -/

/-- The full width `2 u(n) / n` tends to `0` for `ρ = 1` and `α = 1 / 2`. -/
example : Tendsto (fun n : ℕ => 2 * normalMixtureBoundary 1 (1 / 2) n / n) atTop (𝓝 0) :=
  tendsto_two_mul_normalMixtureBoundary_div one_pos (by norm_num)

/-! ### The interval -/

/-- At `n = 1`, `ρ = 1`, `α = 1 / 2` and data `x_i = 5`: the interval is
`(5 - √(2 log 8), 5 + √(2 log 8))`. -/
example :
    normalMixtureInterval 1 (1 / 2) (fun _ ↦ 5) 1 =
      Set.Ioo (5 - √(2 * log 8)) (5 + √(2 * log 8)) := by
  simp only [normalMixtureInterval, Finset.sum_range_one, Nat.cast_one, div_one,
    normalMixtureBoundary_one_half_one]

/-- The interval is open: for data `x_i = m + u(1)`, the value `m` is its left endpoint at `n = 1`
and is not in it. -/
example (m : ℝ) :
    m ∉ normalMixtureInterval 1 (1 / 2) (fun _ ↦ m + normalMixtureBoundary 1 (1 / 2) 1) 1 := by
  intro h
  simp only [normalMixtureInterval, Set.mem_Ioo, Finset.sum_range_one, Nat.cast_one,
    div_one] at h
  linarith [h.1]

/-- The noise-free data `x_i = m`: every interval with `n ≥ 1` contains `m` when `0 < α < 1`. -/
example {ρ : ℝ≥0} (hρ : 0 < ρ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (m : ℝ) {n : ℕ}
    (hn : 1 ≤ n) : m ∈ normalMixtureInterval ρ α (fun _ ↦ m) n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : 0 < normalMixtureBoundary ρ α n / n :=
    div_pos (normalMixtureBoundary_pos hρ hα₀ hα₁ (Nat.cast_nonneg n)) hn'
  simp only [normalMixtureInterval, Set.mem_Ioo, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_div_cancel_left₀ m hn'.ne']
  constructor <;> linarith

/-- The diameter at `n = 1`, `ρ = 1`, `α = 1 / 2`: `2 √(2 log 8)`. -/
example (x : ℕ → ℝ) : Metric.diam (normalMixtureInterval 1 (1 / 2) x 1) = 2 * √(2 * log 8) := by
  rw [diam_normalMixtureInterval, Nat.cast_one, normalMixtureBoundary_one_half_one, div_one]

/-- The diameter at `n = 0` is `0`. -/
example (ρ : ℝ≥0) (α : ℝ) (x : ℕ → ℝ) : Metric.diam (normalMixtureInterval ρ α x 0) = 0 := by
  rw [diam_normalMixtureInterval, Nat.cast_zero, div_zero]

/-- The diameter tends to `0` for `ρ = 1`, `α = 1 / 2` and the data `x_i = i`. -/
example :
    Tendsto (fun n : ℕ => Metric.diam (normalMixtureInterval 1 (1 / 2) (fun i ↦ (i : ℝ)) n))
      atTop (𝓝 0) :=
  tendsto_diam_normalMixtureInterval one_pos (by norm_num) _

/-! ### Crossing probability and coverage -/

/-- Crossing probability for a nondegenerate process: under the law of independent pairs
`N(μ, 1) ⊗ N(μ, 1)`, the standardized differences `D_{n+1} = (y_{n+1} - x_{n+1}) / √2` are
standard normal increments, and their partial sums cross `u(n)` (`ρ = 1`, `α = 1 / 20`) at some
`n ≥ 1` with probability at most `1 / 20`. -/
example (μ : ℝ) :
    (pairedGaussianNullLaw μ 1).real {ω | ∃ n : ℕ, 1 ≤ n ∧ normalMixtureBoundary 1 (1 / 20) n ≤
      |∑ i ∈ Finset.range n, standardizedPairedContrast 1 (i + 1) ω|} ≤ 1 / 20 :=
  measureReal_exists_normalMixtureBoundary_le_abs_sum_le
    (stronglyAdapted_standardizedPairedContrast 1)
    (hasCondSubgaussianMGF_standardizedPairedContrast μ 1) one_pos (by norm_num)

/-- Simultaneous coverage for a nondegenerate process with common conditional mean `3`: the
observations `X_i = D_i + 3`, with `D` as above, give intervals that contain `3` at all times
`n ≥ 1` with probability at least `1 - 1 / 20` (`ρ = 1`, `α = 1 / 20`). -/
example (μ : ℝ) :
    1 - 1 / 20 ≤ (pairedGaussianNullLaw μ 1).real {ω | ∀ n : ℕ, 1 ≤ n →
      (3 : ℝ) ∈
        normalMixtureInterval 1 (1 / 20) (fun i ↦ standardizedPairedContrast 1 i ω + 3) n} :=
  le_measureReal_forall_mem_normalMixtureInterval
    (X := fun i ω ↦ standardizedPairedContrast 1 i ω + 3) 3
    ((stronglyAdapted_standardizedPairedContrast 1).add (stronglyAdapted_const _ (3 : ℝ)))
    (fun i ↦ by
      simpa only [add_sub_cancel_right] using
        hasCondSubgaussianMGF_standardizedPairedContrast μ 1 i)
    one_pos (by norm_num)

section Process

variable {Ω : Type*} {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}

/-- Coverage for the noise-free process `X_i = m`, whose centred increments are `0`. -/
example {ρ : ℝ≥0} (hρ : 0 < ρ) {α : ℝ} (hα : 0 < α) (m : ℝ) :
    1 - α ≤ μ.real {_ω : Ω | ∀ n : ℕ, 1 ≤ n → m ∈ normalMixtureInterval ρ α (fun _ ↦ m) n} :=
  le_measureReal_forall_mem_normalMixtureInterval (μ := μ) (X := fun _ _ ↦ m) m
    (stronglyAdapted_const ℱ m)
    (fun i ↦ by simpa using hasCondSubgaussianMGF_zero_one (μ := μ) (ℱ.le i)) hρ hα

end Process

end MathlibExtTest.NormalMixtureBoundary
