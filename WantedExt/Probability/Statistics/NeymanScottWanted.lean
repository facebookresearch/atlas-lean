/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Neyman–Scott incidental-parameter problem

Observe `n` pairs `y_{i1}, y_{i2}`, independent and Gaussian with mean `α_i` and common variance
`σ²`, where every pair has its own mean `α_i` (an incidental parameter). With
`d_i = y_{i1} - y_{i2}`, the joint maximum-likelihood estimate is `α̂_i = (y_{i1} + y_{i2}) / 2` and
`σ̂² = (1 / (4n)) ∑ d_i²` whenever some `d_i ≠ 0`; if every `d_i = 0` the likelihood is unbounded.
Since `E σ̂² = σ² / 2` and, by the strong law, `σ̂² → σ² / 2` almost surely, the maximum-likelihood
estimate of the structural parameter `σ²` is inconsistent. The differences `d_i ~ N(0, 2σ²)` do not
involve the `α_i`; their likelihood is maximized by `σ̃² = (1 / (2n)) ∑ d_i² = 2 σ̂²`, which is
consistent.

The expectation is stated in the lecture notes cited below for general `T`; the
maximum-likelihood characterization and the two limits are derived here for `T = 2`.

Sources: J. Neyman and E. L. Scott, "Consistent estimates based on partially consistent
observations", Econometrica 16 (1948) 1–32; R. Koenker, lecture notes "Incidental parameters and
dynamic bias in panel data".
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Statistics.NeymanScott
public import MathlibExt.Probability.Statistics.NeymanScottConsistency

@[expose] public section

namespace WantedExt.Probability.Statistics.NeymanScottWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-- **Inconsistency of the maximum-likelihood variance.** Let `μ` be a
probability measure and `y i t`, `i ∈ ℕ`, `t ∈ {0, 1}`, independent real random variables with
`y i t` Gaussian of mean `α_i` (arbitrary reals) and variance `σ² > 0`. Then for every `n ≥ 1`, the
estimate `σ̂²_n` from the first `n` pairs has expectation `σ² / 2`, and `σ̂²_n → σ² / 2` almost
surely as `n → ∞`.

Sources: R. Koenker, lecture notes "Incidental parameters and dynamic bias in panel data", for the
expectation, stated there for general `T`; J. Neyman and E. L. Scott, "Consistent estimates based on
partially consistent observations", Econometrica 16 (1948) 1–32; the almost-sure limit is derived.
-/
public theorem_wanted mleVariance_inconsistent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (α : ℕ → ℝ) (σsq : ℝ≥0) (hσ : 0 < σsq) (y : ℕ → Fin 2 → Ω → ℝ)
    (hind : iIndepFun (fun p : ℕ × Fin 2 => y p.1 p.2) μ)
    (hlaw : ∀ i t, μ.map (y i t) = gaussianReal (α i) σsq) :
    (∀ n : ℕ, 0 < n →
      ∫ ω, mleVariance (fun (i : Fin n) t => y i t ω) ∂μ = (σsq : ℝ) / 2) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => mleVariance (fun (i : Fin n) t => y i t ω)) atTop
        (𝓝 ((σsq : ℝ) / 2))

end WantedExt.Probability.Statistics.NeymanScottWanted
