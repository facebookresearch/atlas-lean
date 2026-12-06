/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.GilbertVarshamovLinear
public import MathlibExt.InformationTheory.HammingBallVolume
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Probability.Distributions.Uniform

namespace InformationTheory

open Cslib.CodingTheory MeasureTheory

/-- Random binary linear codes have distance near the Gilbert–Varshamov bound
with high probability. If `2 * d ≤ n` and `k + t ≤ n * (1 - H₂(d / n))`, a uniformly
sampled binary `k × n` matrix has probability strictly greater than `1 - 2⁻ᵗ` of
encoding every pair of distinct messages at Hamming distance at least `d`, having
rank `k`, and generating a linear code of minimum distance at least `d`.
Here `H₂(p) = Real.binEntropy p / Real.log 2` is entropy in bits, including its
continuous endpoint values. Rank is part of the successful event also when `d = 0`.
At length zero the hypotheses force `k = d = t = 0`, and the empty matrix succeeds.

Source: O. Goldreich, *Computational Complexity: A Conceptual Perspective*,
Cambridge University Press, 2008. -/
theorem_wanted randomLinearCodeDistance (k n d t : ℕ)
    (hhalf : 2 * d ≤ n)
    (hrate : (k : ℝ) + (t : ℝ) ≤
      (n : ℝ) * (1 - Real.binEntropy ((d : ℝ) / (n : ℝ)) / Real.log 2)) :
    letI : MeasurableSpace (Matrix (Fin k) (Fin n) (ZMod 2)) := ⊤
    (1 : ℝ) - (2 : ℝ) ^ (-(t : ℤ)) <
      (Measure.uniformOfFinset
        (Finset.univ : Finset (Matrix (Fin k) (Fin n) (ZMod 2)))
        {G | (∀ x y : Fin k → ZMod 2, x ≠ y →
            d ≤ hammingDist (LinearCode.encode G x) (LinearCode.encode G y)) ∧
          G.rank = k ∧ (d : ℕ∞) ≤ (LinearCode.ofGenerator G).minDist}).toReal

end InformationTheory
