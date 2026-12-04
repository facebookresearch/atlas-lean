/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.SizeDependentSplitting
public import Mathlib

/-!
# Limit of the linear replication process

Deferred results on the constant-probability case of the size-dependent splitting process of
`MathlibExt.Probability.BranchingProcess.SizeDependentSplitting`: the process
`process (fun _ ↦ v) U z₀` in which each individual is replaced by two with probability `v` and
stays alone otherwise, a Galton–Watson process with offspring mean `b = 1 + v`. The statements
concern its normalized limit
`W(z₀) = linearLimit v U z₀ = lim (process (fun _ ↦ v) U z₀ n) / b ^ n`.

## Main statements

In all statements `U` is an array of independent variables uniform on `[0, 1]` under a
probability measure and `0 < v ≤ 1`.

* `tendsto_linearLimit`: `W(z₀)` is an almost sure limit, square integrable, with mean `z₀` and
  variance `z₀ (1 - v) / (1 + v)`.
* `laplace_linearLimit`: the Laplace transform `φ s = E exp (-s W(1))` solves
  `φ (b s) = (1 - v) φ s + v φ s ^ 2` for `s ≥ 0` and has right derivative `-1` at `0`, and it
  is the only Laplace transform of a probability law on `[0, ∞)` with these two properties.
* `laplace_linearLimit_pow`: for `s ≥ 0`, `E exp (-s W(z₀)) = (E exp (-s W(1))) ^ z₀`, the
  Laplace form of `W(z₀) = W_1 + ⋯ + W_{z₀}` with independent copies `W_i` of `W(1)`.
* `linearLimit_pos_and_atomless`: for `z₀ ≥ 1`, `W(z₀) > 0` almost surely, and for `v < 1` the
  law of `W(z₀)` has no atoms.

## References

* P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when
  does it show?", *Journal of Mathematical Biology* 76(3) (2018), 679–695, Mathematical setup
  (Eqs. (3)–(4) and the paragraph after them, citing T. E. Harris, *The Theory of Branching
  Processes*, Theorem 8.2) and The relation to actual observations (the variance
  `z (1 - v)/(1 + v)`). https://doi.org/10.1007/s00285-017-1154-1
-/

@[expose] public section

namespace WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Probability.SizeDependentSplitting

/-- **Martingale limit of the linear replication process.** Let `U` be an array of independent
variables uniform on `[0, 1]` under a probability measure `μ`, let `0 < v ≤ 1` and let `z₀` be an
initial number. Then almost surely `process (fun _ ↦ v) U z₀ n / (1 + v) ^ n` converges to
`linearLimit v U z₀`, which is square integrable with mean `z₀` and variance
`z₀ (1 - v) / (1 + v)`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eq. (4) and the
paragraph before it, and The relation to actual observations (variance `z(1 - v)/(1 + v)`),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem_wanted tendsto_linearLimit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) (z₀ : ℕ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => (process (fun _ => v) U z₀ n ω : ℝ) / (1 + v) ^ n) atTop
        (𝓝 (linearLimit v U z₀ ω))) ∧
      MemLp (linearLimit v U z₀) 2 μ ∧ ∫ ω, linearLimit v U z₀ ω ∂μ = z₀ ∧
      Var[linearLimit v U z₀; μ] = z₀ * (1 - v) / (1 + v)

/-- **Functional equation for the Laplace transform of the linear replication limit.** Let `U` be an
array of independent variables uniform on `[0, 1]` under a probability measure `μ` and `0 < v ≤ 1`,
and let `φ s = ∫ exp (-s linearLimit v U 1) dμ` be the Laplace transform of the limit started from
one individual. Then `φ ((1 + v) s) = (1 - v) φ s + v φ s ^ 2` for `s ≥ 0`, `φ` has right derivative
`-1` at `0`, and every Laplace transform `ψ s = ∫ exp (-s x) dν` of a probability measure `ν` on `ℝ`
with `ν (Iio 0) = 0` that satisfies the same equation for `s ≥ 0` and has right derivative `-1` at
`0` equals `φ` on `[0, ∞)`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, the paragraph
after Eq. (4), citing T. E. Harris, The Theory of Branching Processes, Theorem 8.2,
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem_wanted laplace_linearLimit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) :
    (∀ s : ℝ, 0 ≤ s →
        ∫ ω, Real.exp (-((1 + v) * s) * linearLimit v U 1 ω) ∂μ =
          (1 - v) * ∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ +
            v * (∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ) ^ 2) ∧
      HasDerivWithinAt (fun s : ℝ => ∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ) (-1)
        (Ici 0) 0 ∧
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν (Iio 0) = 0 →
        (∀ s : ℝ, 0 ≤ s → ∫ x, Real.exp (-((1 + v) * s) * x) ∂ν =
          (1 - v) * ∫ x, Real.exp (-s * x) ∂ν + v * (∫ x, Real.exp (-s * x) ∂ν) ^ 2) →
        HasDerivWithinAt (fun s : ℝ => ∫ x, Real.exp (-s * x) ∂ν) (-1) (Ici 0) 0 →
        ∀ s : ℝ, 0 ≤ s → ∫ x, Real.exp (-s * x) ∂ν = ∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ

/-- **Branching property of the linear replication limit.** Let `U` be an array of independent
variables uniform on `[0, 1]` under a probability measure `μ` and `0 < v ≤ 1`. For every initial
number `z₀` and `s ≥ 0`,
`∫ exp (-s linearLimit v U z₀) dμ = (∫ exp (-s linearLimit v U 1) dμ) ^ z₀`: the limit started from
`z₀` individuals has the Laplace transform of a sum of `z₀` independent copies of the limit started
from one.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, the display
`W(Z₀) = ∑_{i=1}^{Z₀} W_i` after Eq. (4), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem_wanted laplace_linearLimit_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) (z₀ : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-s * linearLimit v U z₀ ω) ∂μ =
      (∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ) ^ z₀

/-- **Positivity and continuity of the law of the linear replication limit.** Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, let `0 < v ≤ 1` and
`z₀ ≥ 1`. Then `linearLimit v U z₀ > 0` almost surely, and if `v < 1`, then
`μ {ω | linearLimit v U z₀ ω = x} = 0` for every real `x`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, the paragraph
after Eq. (4) ("i.i.d. with the same continuous distribution as W") and Remark 2,
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem_wanted linearLimit_pos_and_atomless {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    (∀ᵐ ω ∂μ, 0 < linearLimit v U z₀ ω) ∧
      (v < 1 → ∀ x : ℝ, μ {ω | linearLimit v U z₀ ω = x} = 0)

end WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted
