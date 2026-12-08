/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sets with no element dividing a sum of two larger ones (Erdős Problem 13)

Erdős Problem 13: let `A ⊆ {1, …, N}` contain no `a, b, c` with `a ∣ b + c` and `a < min(b, c)`. Is
`|A| ≤ N/3 + O(1)`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace MathlibExt.NumberTheory.NoDivisorOfLargerSumErdosProblem13Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #13, https://www.erdosproblems.com/13 (status PROVED
(LEAN)). UnsolvedMath record UM-30006680 (`EP-13`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`b = c` is allowed in the forbidden configuration, as in the source; the constant is absolute.
Compared with the formal-conjectures statement `ErdosProblems/13.lean` (equivalent; no code
imported).
-/

/-- Erdős Problem 13: there is an absolute constant `C` such that every `A ⊆ {1, …, N}` with no
`a, b, c ∈ A` (`b = c` allowed) satisfying `a < min(b, c)` and `a ∣ b + c` has
`|A| ≤ N/3 + C`. -/
def noDivisorOfLargerSumCardBound : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N,
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → a < c → ¬ a ∣ b + c) →
      (A.card : ℝ) ≤ N / 3 + C

/--
The affirmative answer to Erdős Problem 13: there is a real `C` such that for every `N`, every
`A ⊆ {1, …, N}` with no `a, b, c ∈ A` (`b = c` allowed) satisfying `a < b`, `a < c` and
`a ∣ b + c` has `|A| ≤ N/3 + C`. B. Bedert's preprint arXiv:2301.07065, which erdosproblems.com/13
cites for the answer yes, claims a proof, with `|A| ≤ ⌊N/3⌋ + 1` for all sufficiently large `N`.
Source: T. F. Bloom, Erdős Problems, Problem #13, https://www.erdosproblems.com/13; claimed
resolution: B. Bedert, On a problem of Erdős and Sárközy about sequences with no term dividing the
sum of two larger terms, arXiv:2301.07065 (2023), a preprint, https://arxiv.org/abs/2301.07065.
-/
public theorem_wanted noDivisorOfLargerSumCardBound_holds : noDivisorOfLargerSumCardBound

end MathlibExt.NumberTheory.NoDivisorOfLargerSumErdosProblem13Wanted
