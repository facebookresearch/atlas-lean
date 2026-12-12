/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.Erdos258IrrationalityWanted

open scoped BigOperators

/-- Erdős Problem #258 [EP-258] (cf. [ErSt71], [Er48]): sequence of positive
integers with limit at infinity, divisor-function weighted series, and its
irrationality question. Clause list from the source: (1) quantifier domain
`a : ℕ → ℕ` for `(a₁, a₂, …)`; (2) positivity `∀ n, 0 < a n`; (3) divergence
`Filter.Tendsto a Filter.atTop Filter.atTop` for `aₙ → ∞`; (4) `τ(n)` is
`(Nat.divisors (n + 1)).card`; (5) denominator `∏ i ∈ Finset.range (n + 1), (a i : ℝ)`
for `a₁ ⋯ aₙ₊₁`; (6) claim `Irrational` of `∑' n : ℕ, τ(n + 1) / (a₁ ⋯ aₙ₊₁)`.
UnsolvedMath record `EP-258`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0. -/
def conjecture : Prop :=
  ∀ (a : ℕ → ℕ), (∀ n, 0 < a n) →
    Filter.Tendsto a (Filter.atTop : Filter ℕ) (Filter.atTop : Filter ℕ) →
    Irrational (∑' n : ℕ, ((Nat.divisors (n + 1)).card : ℝ) / ∏ i ∈ Finset.range (n + 1), (a i : ℝ))

/--
Claimed to hold (unrefereed): The maintained database records an affirmative resolution, and the cited note
proves exactly the general case (no monotonicity), matching the Lean indexing: sum over n >= 0
of tau(n+1)/prod_{i<=n} a_i is sum_{n>=1} tau(n)/(a_1...a_n). Positivity and Tendsto atTop are
as in the source. Single target, is claimed to hold. Caveat: the note depends on the Tao–Teräväinen theorem;
refereeing status was not checked. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: Erdős Problems #258,
https://www.erdosproblems.com/258; Chojecki and GPT-5.4 Pro, A short note on Erdős Problem #258
(14 April 2026), https://www.ulam.ai/research/erdos258.pdf. Moved from
`OpenConjectures/NumberTheory/Erdos258Irrationality`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.Erdos258IrrationalityWanted
