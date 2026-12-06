/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Quantum.Shor.ContinuedFractions
public import MathlibExt.Computability.Complexity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Size
public import Mathlib.Order.Interval.Set.Defs

/-!
# Polynomial-time recovery of a rational number from its binary prefix
-/

@[expose] public section

namespace Cslib.Numerical.RationalBinaryPrefix

/-- The number of fractional bits, equal to `⌈2 log₂ N⌉` for `N ≥ 1`. -/
def prefixBitCount (N : ℕ) : ℕ := Nat.clog 2 (N ^ 2)

/-- The denominator of the dyadic cell. -/
def dyadicScale (N : ℕ) : ℕ := 2 ^ prefixBitCount N

/-- The half-open cell represented by the integer value of the fixed-length prefix. -/
def prefixCell (N k : ℕ) : Set ℚ :=
  Set.Ico ((k : ℚ) / dyadicScale N) (((k : ℚ) + 1) / dyadicScale N)

/-- The rational midpoint of the prefix cell. -/
def prefixMidpoint (N k : ℕ) : ℚ := (2 * (k : ℚ) + 1) / (2 * dyadicScale N)

/-- Mathlib's binary natural encoding, with the existing self-delimiting product framing. -/
def binaryPairEncoding : Computability.Encoding (ℕ × ℕ) Bool :=
  letI : MetaMathlibExt.BitstringEncoding ℕ :=
    { toEncoding := Computability.encodingNatBool }
  MetaMathlibExt.BitstringEncoding.toEncoding

/-- **Polynomial-time recovery of a rational number from a binary prefix.** For `N ≥ 1`,
the first `⌈2 log₂ N⌉` fractional bits of a reduced fraction `0 ≤ j < r ≤ N` specify a
half-open cell of width at most `1 / N²`. A single function recovers the reduced pair
`(j, r)` from `(N, k)`, where `k` is the prefix value and leading zeroes are determined by
`N`. Its binary input length is at most `4 * N.size + 1`, so polynomial time in the input
length is polynomial in `1 + log N`. The reduced pair is unique in the cell, and the
fraction is a continued-fraction convergent of the cell's midpoint, including `r = N`.

Sources: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009; G. H. Hardy and E. M. Wright, *An Introduction to the Theory of
Numbers*, 6th ed., Oxford University Press, 2008. -/
theorem_wanted exists_polyTime_recover_of_binaryPrefix :
    ∃ recover : ℕ × ℕ → ℕ × ℕ,
      MetaMathlibExt.ComplexityTheory.IsPolyTimeWithEncoding
        binaryPairEncoding binaryPairEncoding recover ∧
      ∀ N j r k : ℕ, 1 ≤ N → j < r → r ≤ N → Nat.Coprime j r →
        k = j * dyadicScale N / r →
        prefixBitCount N = ⌈2 * Real.logb 2 (N : ℝ)⌉₊ ∧
        k < dyadicScale N ∧
        (1 : ℚ) / dyadicScale N ≤ 1 / (N : ℚ) ^ 2 ∧
        (j : ℚ) / r ∈ prefixCell N k ∧
        (binaryPairEncoding.encode (N, k)).length ≤ 4 * N.size + 1 ∧
        recover (N, k) = (j, r) ∧
        (∀ j' r' : ℕ, j' < r' → r' ≤ N → Nat.Coprime j' r' →
          (j' : ℚ) / r' ∈ prefixCell N k → (j', r') = (j, r)) ∧
        ∃ n : ℕ, (j : ℚ) / r = Real.convergent (prefixMidpoint N k : ℝ) n

end Cslib.Numerical.RationalBinaryPrefix
