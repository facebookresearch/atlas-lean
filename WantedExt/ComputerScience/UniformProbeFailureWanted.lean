/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- The one-based index of the first probe in `free`, or zero if no probe is free. -/
def firstFreeProbeIndex {n k : ℕ} (free : Finset (Fin n)) (probe : Fin k → Fin n) : ℕ :=
  let successful := Finset.univ.filter fun i ↦ probe i ∈ free
  if h : successful.Nonempty then (successful.min' h).val + 1 else 0

/-- For `k ≥ 1` independent uniform probes into a fixed nonempty finite subarray with free-slot
fraction `0 < ε ≤ 1`, the probability of all probes hitting occupied slots is `(1 - ε)^k`,
bounded by `exp (-ε * k)`. Success within these probes has positive probability, and the
conditional expectation of the one-based first-free index is at most `ε⁻¹`.

The slots of the subarray are `Fin n`; the single fixed finset `free` encodes that the subarray
is unchanged. Measurability is made explicit for the probability-space formulation.

Source: Martín Farach-Colton, Andrew Krapivin, and William Kuszmaul,
*Optimal Bounds for Open Addressing Without Reordering*, FOCS 2024, arXiv:2501.02305. -/
theorem_wanted uniformProbes_failure_and_conditional_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n k : ℕ) (hn : 0 < n) (hk : 1 ≤ k) (free : Finset (Fin n)) (ε : ℝ)
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hε_fraction : ε = (free.card : ℝ) / (n : ℝ))
    (probe : Fin k → Ω → Fin n) (hprobe : ∀ i, Measurable (probe i))
    (huniform : ∀ i, μ.map (probe i) = Measure.uniformOfFinset Finset.univ)
    (hindep : iIndepFun probe μ) :
    let failure : Set Ω := {ω | ∀ i, probe i ω ∉ free}
    let success : Set Ω := failureᶜ
    (μ failure).toReal = (1 - ε) ^ k ∧
      (1 - ε) ^ k ≤ Real.exp (-ε * (k : ℝ)) ∧
      0 < μ success ∧
      (∫ ω, (firstFreeProbeIndex free (fun i ↦ probe i ω) : ℝ)
        ∂cond μ success) ≤ ε⁻¹

end ProbabilityTheory
