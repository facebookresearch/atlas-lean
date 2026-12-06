/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.HoeffdingBounded

public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

/-- **Tail bound for the centered binomial distribution.** For `η ≥ 1`, let two blocks of
`η` jointly independent uniform bits be real-valued random variables on a probability space.
Almost-everywhere measurability, almost-sure values in `{0, 1}`, and mean `1/2` express the
fair-bit assumptions. For every real `B > 0`, the absolute difference of their sums is at
least `B` with probability at most `4 * exp (-B² / (2η))`.

Source: Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*,
J. Amer. Statist. Assoc. 58(301) (1963), Theorem 2; NIST, *Module-Lattice-Based
Key-Encapsulation Mechanism Standard*, FIPS 203 (2024), §4.2.2, Algorithm 8, before modular
reduction. The bound follows from
`MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le` and a union bound. -/
theorem_wanted measureReal_abs_sub_bit_sums_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : ℕ} (hη : 1 ≤ η)
    {X : Fin 2 × Fin η → Ω → ℝ} (hind : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hbit : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 1 / 2) {B : ℝ} (hB : 0 < B) :
    μ.real {ω | B ≤ |(∑ i, X (0, i) ω) - ∑ i, X (1, i) ω|} ≤
      4 * Real.exp (-B ^ 2 / (2 * η))

end ProbabilityTheory
