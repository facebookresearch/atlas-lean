/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.BinaryRelativeEntropyBinaryRelativeEntropySpec
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Convexity of the binary relative entropy

For success probabilities `p, q ∈ [0, 1]`, the slices `p ↦ d(p, q)` and
`q ↦ d(p, q)` of the binary relative entropy are convex on `[0, 1]` with values
in `(-∞, ∞]`, `d` is nonnegative and vanishes exactly on the diagonal, and each
slice has a unique minimiser.
-/

@[expose] public section

namespace InformationTheory

open scoped ENNReal

/-- **Convexity of the binary relative entropy.** For success probabilities
`p, q ∈ [0, 1]`, the slices `p ↦ d(p, q)` and `q ↦ d(p, q)` of the binary
relative entropy are convex on `[0, 1]` with values in `(-∞, ∞]`: for
`a, b, λ ∈ [0, 1]`,
`d(λa + (1 - λ)b, q) ≤ λ d(a, q) + (1 - λ) d(b, q)` and
`d(p, λa + (1 - λ)b) ≤ λ d(p, a) + (1 - λ) d(p, b)`, with `0 * ∞ = 0`.
Moreover `d ≥ 0` with equality if and only if `p = q`, so `d(·, q)` is uniquely
minimised at `q` and `d(p, ·)` is uniquely minimised at `p`.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge
University Press, 2020, Lemma 10.2(a), authors' online edition, p. 134
(https://tor-lattimore.com/downloads/book/book.pdf). -/
theorem_wanted binaryRelativeEntropy_convex :
    (∀ (x y q t : unitInterval),
      binaryRelativeEntropy (Set.Icc.convexComb x y t) q ≤
        ((unitInterval.toNNReal (unitInterval.symm t) : ℝ≥0∞) : EReal) *
          binaryRelativeEntropy x q +
        ((unitInterval.toNNReal t : ℝ≥0∞) : EReal) * binaryRelativeEntropy y q) ∧
    (∀ (p x y t : unitInterval),
      binaryRelativeEntropy p (Set.Icc.convexComb x y t) ≤
        ((unitInterval.toNNReal (unitInterval.symm t) : ℝ≥0∞) : EReal) *
          binaryRelativeEntropy p x +
        ((unitInterval.toNNReal t : ℝ≥0∞) : EReal) * binaryRelativeEntropy p y) ∧
    (∀ p q : unitInterval, 0 ≤ binaryRelativeEntropy p q) ∧
    (∀ p q : unitInterval, binaryRelativeEntropy p q = 0 ↔ p = q) ∧
    (∀ q p : unitInterval,
      binaryRelativeEntropy q q ≤ binaryRelativeEntropy p q ∧
        (binaryRelativeEntropy p q = binaryRelativeEntropy q q → p = q)) ∧
    ∀ p q : unitInterval,
      binaryRelativeEntropy p p ≤ binaryRelativeEntropy p q ∧
        (binaryRelativeEntropy p q = binaryRelativeEntropy p p → q = p)

end InformationTheory
