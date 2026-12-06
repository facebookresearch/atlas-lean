/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biochemistry.PCRObservabilityThreshold
public import Mathlib

/-!
# Observability threshold of real-time PCR: the deferred limit theorems

Deferred limit theorems for the PCR branching process of
`Domains.Biology.Biochemistry.PCRObservabilityThreshold`. There, `density v K U z₀ n` is the
number of DNA molecules after `n` cycles divided by the Michaelis–Menten constant `K`, the
counts are driven by an array `U` of independent uniform variables, `limitFunction v` is the
limit `H` of rescaled iterates of the mean map, and `linearLimit v U z₀` is the normalized
limit `W(z₀)` of the linear replication process with constant probability `v`, driven by the
same array. With `b = 1 + v`, the density reaches order one near cycle `log_b K`, where it
converges in distribution to `H (W(z₀))`.

## Main statements

In all statements `U` is an array of independent variables uniform on `[0, 1]` under a
probability measure, `0 < v ≤ 1` and the initial count `z₀` is fixed.

* `tendsto_integral_density_logb`: along `K = b ^ m`, `density v K U z₀ m → H (W(z₀))` in
  distribution as `m → ∞`.
* `tendsto_integral_density_sequence`: the sequences `k ↦ density v K U z₀ (m + k)`, `k ∈ ℤ`,
  converge in distribution in `ℝ ^ ℤ` to `k ↦ H (b ^ k W(z₀))`.
* `tendstoInMeasure_density_floor_logb`: for general `K → ∞`,
  `density v K U z₀ ⌊log_b K⌋ - H (W(z₀) b ^ (⌊log_b K⌋ - log_b K)) → 0` in probability.
* `limitSequence_continuous`: for `v < 1` and `z₀ ≥ 1` the limit sequence is almost surely
  strictly increasing, and each entry has an atomless law and positive variance.

## References

* P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when
  does it show?", *Journal of Mathematical Biology* 76(3) (2018), 679–695, Mathematical setup
  (Theorem 2, Corollary 1 and Remark 2). https://doi.org/10.1007/s00285-017-1154-1
-/

@[expose] public section

namespace WantedExt.Biology.Biochemistry.PCRObservabilityThresholdWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Probability.SizeDependentSplitting
open Domains.Biology.Biochemistry.PCRObservabilityThreshold

/-- **Observability of real-time PCR at cycle log base 1+v of K.** Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, let `0 < v ≤ 1`,
and fix the initial count `z₀`. Along the Michaelis–Menten constants `K = (1 + v) ^ m`, for
which `log_{1+v} K = m` is an integer, the density after `m` cycles converges in distribution
to `limitFunction v (linearLimit v U z₀)` as `m → ∞`: for every bounded continuous
`g : ℝ → ℝ`, `∫ g (density v ((1 + v) ^ m) U z₀ m) dμ` converges to
`∫ g (limitFunction v (linearLimit v U z₀)) dμ`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Theorem 2,
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem_wanted tendsto_integral_density_logb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) (z₀ : ℕ) (g : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun m : ℕ => ∫ ω, g (density v ((1 + v) ^ m) U z₀ m ω) ∂μ) atTop
      (𝓝 (∫ ω, g (limitFunction v (linearLimit v U z₀ ω)) ∂μ))

/-- **Convergence of the density sequences around the threshold cycle.** Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, let `0 < v ≤ 1`, and
fix the initial count `z₀`. Along `K = (1 + v) ^ m`, the random sequences
`k ↦ density v K U z₀ (m + k)`, `k ∈ ℤ` (with cycle index `(m + k).toNat`, so `0` for
`m + k < 0`), converge in distribution in `ℤ → ℝ` with the product topology to
`k ↦ limitFunction v ((1 + v) ^ k linearLimit v U z₀)`: for every bounded continuous
`G : (ℤ → ℝ) → ℝ` the expectations of `G` converge. Where `linearLimit v U z₀ ≥ 0`,
`limitFunction_pow_mul` identifies the entry `k ≥ 0` of the limit with
`(meanMap v)^[k] (limitFunction v (linearLimit v U z₀))`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Corollary 1 and
Eq. (6), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem_wanted tendsto_integral_density_sequence {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ)
    {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) (z₀ : ℕ) (G : BoundedContinuousFunction (ℤ → ℝ) ℝ) :
    Tendsto (fun m : ℕ => ∫ ω, G (fun k : ℤ =>
        density v ((1 + v) ^ m) U z₀ ((m : ℤ) + k).toNat ω) ∂μ) atTop
      (𝓝 (∫ ω, G (fun k : ℤ => limitFunction v ((1 + v) ^ k * linearLimit v U z₀ ω)) ∂μ))

/-- **Threshold cycle for a general Michaelis–Menten constant.** Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, let `0 < v ≤ 1`,
and fix the initial count `z₀`. Write `n K = ⌊log_{1+v} K⌋₊`. As `K → ∞`, the difference
`density v K U z₀ (n K) - limitFunction v (linearLimit v U z₀ (1 + v) ^ (n K - log_{1+v} K))`
converges to `0` in probability, the real power being `Real.rpow`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Remark 2 (the
rounding correction, stated there as convergence in distribution to `0`),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem_wanted tendstoInMeasure_density_floor_logb {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ)
    {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) (z₀ : ℕ) :
    TendstoInMeasure μ (fun K : ℝ => fun ω =>
        density v K U z₀ ⌊Real.logb (1 + v) K⌋₊ ω -
          limitFunction v (linearLimit v U z₀ ω *
            (1 + v) ^ ((⌊Real.logb (1 + v) K⌋₊ : ℝ) - Real.logb (1 + v) K))) atTop
      (fun _ => 0)

/-- **Continuous strictly increasing entries of the PCR limit sequence.** Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, let `0 < v < 1` and
let the initial count satisfy `z₀ ≥ 1`. Then almost surely the sequence
`k ↦ limitFunction v ((1 + v) ^ k linearLimit v U z₀)`, `k ∈ ℤ`, is strictly increasing, and
for every `k` its entry has `μ {entry = x} = 0` for every real `x` and positive variance.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Remark 2, and The
relation to actual observations (strictly increasing trajectories with continuous entries),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem_wanted limitSequence_continuous {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    (∀ᵐ ω ∂μ, StrictMono fun k : ℤ => limitFunction v ((1 + v) ^ k * linearLimit v U z₀ ω)) ∧
      ∀ k : ℤ, (∀ x : ℝ, μ {ω | limitFunction v ((1 + v) ^ k * linearLimit v U z₀ ω) = x} = 0) ∧
        0 < Var[fun ω => limitFunction v ((1 + v) ^ k * linearLimit v U z₀ ω); μ]

end WantedExt.Biology.Biochemistry.PCRObservabilityThresholdWanted
