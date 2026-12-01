/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Numerical.RationalPrefixRecovery
public import CSLibExt.Algorithms.Quantum.Shor.ContinuedFractions
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Polynomial-time recovery of a rational number from a binary prefix

The recovery input is `(N, k)`: the denominator bound and the integer value of
its fixed-length fractional prefix. The canonical binary encodings are used
for both the input pair and the reduced output pair. The complexity statement
requires a polynomial-time machine, not only a bound on Euclidean divisions.

References: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
Cambridge University Press, 2009; G. H. Hardy and E. M. Wright, *An Introduction
 to the Theory of Numbers*, 6th ed., Oxford University Press, 2008.
-/

namespace Cslib.Numerical.RationalPrefix

/-- **Polynomial-time recovery of a rational number from a binary prefix.** For `1 ≤ N`,
a reduced proper fraction with denominator at most `N` is the only such fraction in its
half-open cell of width `2 ^ (-⌈2 log₂ N⌉)`. A single binary polynomial-time function
recovers the reduced numerator and denominator from the bound and prefix value. The
fraction is a convergent of the cell's midpoint. -/
public theorem_wanted exists_polyTime_recover_of_binaryPrefix :
    ∃ recover : ℕ × ℕ → ℕ × ℕ,
      MetaMathlibExt.ComplexityTheory.IsPolyTime recover ∧
      ∀ N : ℕ, 1 ≤ N → ∀ j r k : ℕ,
        ReducedWithin N j r → (j : ℚ) / r ∈ prefixCell N k →
        recover (N, k) = (j, r) ∧
          (∀ j' r' : ℕ, ReducedWithin N j' r' → (j' : ℚ) / r' ∈ prefixCell N k →
            (j', r') = (j, r)) ∧
          ∃ n : ℕ, (j : ℚ) / r = Real.convergent (prefixMidpoint N k : ℝ) n

end Cslib.Numerical.RationalPrefix
