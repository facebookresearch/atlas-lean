/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.EReal.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli

@[expose] public section

namespace InformationTheory

/-- The term `a * log (a / b)` for nonnegative real arguments, with a zero
numerator contributing zero and a positive numerator over zero contributing infinity.

In Lattimore and Szepesvári, *Bandit Algorithms* (2020), Definition 10.1, the term is used for the
two pairs of Bernoulli probabilities `(p, q)` and `(1 - p, 1 - q)` with `p, q ∈ [0, 1]`. -/
noncomputable def binaryRelativeEntropyTerm (a b : ℝ) : EReal :=
  if a = 0 then 0 else if b = 0 then ⊤ else (a * Real.log (a / b) : ℝ)

/-- Binary relative entropy in nats on the closed unit square: for `p, q ∈ [0, 1]`,
`d(p, q) = T(p, q) + T(1 - p, 1 - q)`, where `T` is `binaryRelativeEntropyTerm`. -/
noncomputable def binaryRelativeEntropy (p q : unitInterval) : EReal :=
  binaryRelativeEntropyTerm p q +
    binaryRelativeEntropyTerm (1 - (p : ℝ)) (1 - (q : ℝ))

/-- Binary relative entropy is the sum of the two extended logarithmic terms,
each strictly above negative infinity. In the open unit square it equals the
real formula `p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))`.
Its boundary values use the limiting logarithmic conventions: zero numerators
contribute zero, and positive numerators over zero contribute infinity.
It equals the relative entropy between the Bernoulli laws and is nonnegative.

Sources: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge
University Press, 2020, Definition 10.1
(https://tor-lattimore.com/downloads/book/book.pdf); Y. Polyanskiy and Y. Wu,
*Information Theory: From Coding to Learning*, Cambridge University Press,
2025 (prepublication version of 16 August 2024), Example 2.1, equation (2.6). -/
theorem_wanted binaryRelativeEntropy_spec (p q : unitInterval) :
    (⊥ : EReal) < binaryRelativeEntropyTerm p q ∧
    (⊥ : EReal) < binaryRelativeEntropyTerm (1 - (p : ℝ)) (1 - (q : ℝ)) ∧
    (⊥ : EReal) < binaryRelativeEntropy p q ∧
    (0 < (p : ℝ) → (p : ℝ) < 1 → 0 < (q : ℝ) → (q : ℝ) < 1 →
      binaryRelativeEntropy p q =
        (((p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) +
          (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ))) : ℝ) : EReal)) ∧
    binaryRelativeEntropy 0 q =
      (if q = 1 then ⊤ else (Real.log (1 / (1 - (q : ℝ))) : EReal)) ∧
    binaryRelativeEntropy 1 q =
      (if q = 0 then ⊤ else (Real.log (1 / (q : ℝ)) : EReal)) ∧
    binaryRelativeEntropy p 0 = (if p = 0 then 0 else ⊤) ∧
    binaryRelativeEntropy p 1 = (if p = 1 then 0 else ⊤) ∧
    binaryRelativeEntropy p q =
      (klDiv (ProbabilityTheory.bernoulliMeasure true false p)
        (ProbabilityTheory.bernoulliMeasure true false q) : EReal) ∧
    0 ≤ binaryRelativeEntropy p q

end InformationTheory
