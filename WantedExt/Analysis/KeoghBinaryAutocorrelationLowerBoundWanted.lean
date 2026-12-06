/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Keogh's binary autocorrelation lower-bound conjecture
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.KeoghBinaryAutocorrelationLowerBoundWanted

open scoped BigOperators

/-- The aperiodic autocorrelation at shift `k` of the initial segment
`a 0, ..., a n`. -/
def autocorrelation (a : ℕ → ℤ) (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc k n, a j * a (j - k)

/-- Keogh's Problem 4.21: the nonzero aperiodic autocorrelations of every
finite binary sequence have total squared magnitude bounded below by a
positive absolute constant times the square of its degree. -/
def conjecture : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ n : ℕ, 0 < n →
      ∀ a : ℕ → ℤ, (∀ k ≤ n, a k = 1 ∨ a k = -1) →
        A * (n : ℝ) ^ 2 <
          ∑ k ∈ Finset.Icc 1 n, (autocorrelation a n k : ℝ) ^ 2

/--
Claimed not to hold (unrefereed): Target: exists A>0 with sum_{k=1..n} c_k^2 > A n^2 for every +-1 sequence of
degree n. Parseval gives 2 sum c_k^2 = ||P||_4^4 - N^2 <= (||P||_inf^2 - N) N <= ((1+eta)^2-1)
N^2 for the Lean polynomials, which is below A n^2 once eta is small and n large. Parseval with
the replayed sup bound gives autocorrelation energy <= ((1+eta)^2-1) N^2/2, below A n^2 for
small eta; the replayed finite-flatness theorem (p=4) gives the same conclusion independently.
This records external mathematics; no external Lean proof was replayed or imported by this
migration. Source: OpenAI, "Asymptotically minimal maxima of real Littlewood polynomials" (Sep
23 2026); see also "Ultraflat real Littlewood polynomials" (Oct 5 2026),
https://github.com/openai/math/blob/main/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/AsymptoticallyMinimalLittlewood.json (solution module
OAI.Analysis.Littlewood.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv.
Moved from `OpenConjectures/Analysis/KeoghBinaryAutocorrelationLowerBound`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Analysis.KeoghBinaryAutocorrelationLowerBoundWanted
