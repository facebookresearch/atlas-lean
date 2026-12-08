/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import WantedExt.Biology.EffectiveSampleSizeWanted

@[expose] public section

namespace WantedExt.Biology.FamilyEffectiveSampleSizeWanted

open Matrix MeasureTheory ProbabilityTheory
open WantedExt.Biology.EffectiveSampleSizeWanted (benchmarkMultiplier)

/-- **Effective sample size multiplier for families of equally related members.**
A finite nonempty set of families, each with `s ≥ 2` members and within-family relatedness
`0 ≤ r < 1`, has relationship matrix `K` with blocks `(1 - r) I + r J`, where `J` is the
all-ones matrix; different families are unrelated. For trait covariance
`V = σa² K + σr² I`, assume `σa² + σr² > 0`, so the trait covariance is nonsingular.
The trace approximation `γβ = tr(V⁻¹ K)/N`, with `N = s * card F`, equals
`s⁻¹ ((rs + 1 - r)/((rs + 1 - r)σa² + σr²) +
(s - 1)(1 - r)/((1 - r)σa² + σr²))`.
For square-integrable, mean-zero random genotypes with covariance `K`, this is the mean
of the existing benchmark ESS multiplier. At `s = 2` and `r = 1/2`, the formula is
`(1/2)((3/2)/((3/2)σa² + σr²) + (1/2)/((1/2)σa² + σr²))`.

Finiteness, nonemptiness, positive total trait variance and the genotype moment conditions
make the population normalization, inverse covariance and expectation precise.

Source: A. Ziyatdinov, J. Kim, D. Prokopenko, F. Privé, F. Laporte, P.-R. Loh,
P. Kraft and H. Aschard, "Estimating the effective sample size in association studies of
quantitative traits", G3: Genes, Genomes, Genetics (2021), jkab057, Results Eqs. (28) and
(31), https://doi.org/10.1093/g3journal/jkab057. -/
public theorem_wanted family_effective_sample_size
    (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F]
    (s : ℕ) (hs : 2 ≤ s) (r : ℝ) (hr : 0 ≤ r) (hr_lt : r < 1)
    (σa σr : ℝ) (hσ : 0 < σa ^ 2 + σr ^ 2) :
    let K : Matrix (Fin s × F) (Fin s × F) ℝ :=
      Matrix.blockDiagonal (fun _ : F =>
        (1 - r) • (1 : Matrix (Fin s) (Fin s) ℝ) +
          r • Matrix.of (fun _ _ : Fin s => (1 : ℝ)))
    let V := σa ^ 2 • K + σr ^ 2 • (1 : Matrix (Fin s × F) (Fin s × F) ℝ)
    let N : ℝ := Fintype.card (Fin s × F)
    let γβ := (V⁻¹ * K).trace / N
    γβ = (1 / (s : ℝ)) *
      ((r * (s : ℝ) + 1 - r) /
          ((r * (s : ℝ) + 1 - r) * σa ^ 2 + σr ^ 2) +
        (((s : ℝ) - 1) * (1 - r)) / ((1 - r) * σa ^ 2 + σr ^ 2)) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : Ω → (Fin s × F) → ℝ),
      (∀ i, MemLp (fun ω => W ω i) 2 μ) →
      (∀ i, ∫ ω, W ω i ∂μ = 0) →
      (∀ i j, cov[fun ω => W ω i, fun ω => W ω j; μ] = K i j) →
      (∫ ω, benchmarkMultiplier V (W ω) ∂μ) = γβ) ∧
    (s = 2 → r = 1 / 2 →
      γβ = (1 / 2) *
        ((3 / 2) / ((3 / 2) * σa ^ 2 + σr ^ 2) +
          (1 / 2) / ((1 / 2) * σa ^ 2 + σr ^ 2)))

end WantedExt.Biology.FamilyEffectiveSampleSizeWanted
