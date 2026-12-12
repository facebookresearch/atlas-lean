/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.FamilyEffectiveSampleSize
import Mathlib.Tactic.NormNum

/-! Tests for the effective sample size multiplier of families of equally related members:
pairs of relatives with relatedness `1/2` and unit variance components have multiplier `7/15`,
and for mean-zero genotypes with covariance `K` the mean benchmark multiplier equals the closed
form. -/

namespace DomainsTest.Biology.StatisticalGenetics.FamilyEffectiveSampleSize

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.EffectiveSampleSizeWanted (benchmarkMultiplier)
open WantedExt.Biology.FamilyEffectiveSampleSizeWanted (family_effective_sample_size)

/-- Pairs of relatives with relatedness `1/2` and unit variance components have multiplier
`7/15`. -/
example :
    let K : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℝ :=
      Matrix.blockDiagonal (fun _ : Unit =>
        (1 - 1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 / 2 : ℝ) • Matrix.of (fun _ _ : Fin 2 => (1 : ℝ)))
    let V := (1 : ℝ) ^ 2 • K + (1 : ℝ) ^ 2 • (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℝ)
    (V⁻¹ * K).trace / (Fintype.card (Fin 2 × Unit) : ℝ) = 7 / 15 := by
  refine (family_effective_sample_size.{0, 0} Unit 2 le_rfl (1 / 2) (by norm_num) (by norm_num) 1 1
    (by norm_num)).1.trans ?_
  norm_num

/-- For mean-zero genotypes with covariance `K`, the mean benchmark multiplier is the closed
form. -/
example (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F] (s : ℕ) (hs : 2 ≤ s) (r : ℝ)
    (hr : 0 ≤ r) (hr_lt : r < 1) (σa σr : ℝ) (hσ : 0 < σa ^ 2 + σr ^ 2) (Ω : Type*)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → (Fin s × F) → ℝ)
    (hW : ∀ i, MemLp (fun ω => W ω i) 2 μ) (hmean : ∀ i, ∫ ω, W ω i ∂μ = 0)
    (hcov : ∀ i j, cov[fun ω => W ω i, fun ω => W ω j; μ] =
      Matrix.blockDiagonal (fun _ : F =>
        (1 - r) • (1 : Matrix (Fin s) (Fin s) ℝ) +
          r • Matrix.of (fun _ _ : Fin s => (1 : ℝ))) i j) :
    ∫ ω, benchmarkMultiplier
      (σa ^ 2 • Matrix.blockDiagonal (fun _ : F =>
        (1 - r) • (1 : Matrix (Fin s) (Fin s) ℝ) +
          r • Matrix.of (fun _ _ : Fin s => (1 : ℝ))) +
        σr ^ 2 • (1 : Matrix (Fin s × F) (Fin s × F) ℝ)) (W ω) ∂μ =
      (1 / (s : ℝ)) *
        ((r * (s : ℝ) + 1 - r) / ((r * (s : ℝ) + 1 - r) * σa ^ 2 + σr ^ 2) +
          (((s : ℝ) - 1) * (1 - r)) / ((1 - r) * σa ^ 2 + σr ^ 2)) := by
  obtain ⟨h₁, h₂⟩ := family_effective_sample_size F s hs r hr hr_lt σa σr hσ
  exact (h₂ Ω μ W hW hmean hcov).trans h₁

end DomainsTest.Biology.StatisticalGenetics.FamilyEffectiveSampleSize
