/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Privacy.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A private mechanism guesses few secret bits
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Cslib.Crypto.Privacy

/-- An `(ε, δ)`-differentially private mechanism on `n`-bit databases, for Hamming
adjacency, agrees with a uniformly random input on at most
`n * exp ε / (1 + exp ε) + n * δ / (1 + exp ε)` coordinates in expectation.
The expectation averages over both the input and the conditional output law.
Each output law is a probability measure, as required for a randomized mechanism;
no independence among output coordinates is assumed, and `n = 0` is included.
Equivalently, the expected number of errors is at least `n * (1 - δ) / (1 + exp ε)`.

Source: Cynthia Dwork and Aaron Roth, *The Algorithmic Foundations of Differential
Privacy*, Foundations and Trends in Theoretical Computer Science, 2014. -/
public theorem_wanted expectedBitAgreement_le_of_differentiallyPrivate
    (n : ℕ) (G : (Fin n → Bool) → Measure (Fin n → Bool))
    [hG : ∀ d, IsProbabilityMeasure (G d)] (ε δ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hprivate : DifferentiallyPrivate hammingAdj G ε (ENNReal.ofReal δ)) :
    (𝔼 d : Fin n → Bool, ∫ y, (∑ i : Fin n, if y i = d i then (1 : ℝ) else 0) ∂G d) ≤
      Real.exp ε / (1 + Real.exp ε) * n + δ / (1 + Real.exp ε) * n

end Cslib.Crypto.Privacy
