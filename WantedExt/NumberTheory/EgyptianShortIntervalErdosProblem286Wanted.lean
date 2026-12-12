/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Egyptian fractions for 1 in short intervals (Erdős Problem 286)

Erdős Problem 286: let `k ≥ 2`. Is there an interval `I` of width `(e - 1 + o(1)) k` and integers
`n₁ < ⋯ < n_k ∈ I` with `1 = 1/n₁ + ⋯ + 1/n_k`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace MathlibExt.NumberTheory.EgyptianShortIntervalErdosProblem286Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #286, https://www.erdosproblems.com/286 (status
PROVED); P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory
(1980), p. 33. UnsolvedMath record UM-30006806 (`EP-286`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

The `o(1)` is asymptotic in `k`, so the claim concerns all large `k` (for `k = 2` there is no
representation at all). In that form it follows from Martin's Theorem 1 (Acta Arith. 2000): for
each `k ≥ 3`, some `k`-term representation of `1` has largest denominator
`(e / (e - 1) + o(1)) k`, below `(e - 1) k` for large `k`. Croot (Acta Arith. 2001), noting that
this 1980 statement misstates Erdős and Graham's question, whose width is `(1 + o(1)) k`, proves
that form for infinitely many `k`. An interval can be enlarged, so "width `(e - 1 + o(1)) k`" is
stated as width at most `(e - 1 + ε) k` for every `ε > 0` and all large `k`. Compared with the
formal-conjectures statement `ErdosProblems/286.lean` (equivalent, stated there with an explicit
`o(1)` function; no code imported).
-/

open Filter

/-- Erdős Problem 286: for every `ε > 0` and all sufficiently large `k` there are integers
`0 < n₁ < ⋯ < n_k` with `1 = 1/n₁ + ⋯ + 1/n_k` lying in an interval of width at most
`(e - 1 + ε) k`, i.e. of width `(e - 1 + o(1)) k`. -/
def unitFractionsInShortInterval : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∃ S : Finset ℕ, S.card = k ∧ 0 ∉ S ∧
    ∑ n ∈ S, (1 : ℚ) / n = 1 ∧ ∀ m ∈ S, ∀ n ∈ S, (n : ℝ) - m ≤ (Real.exp 1 - 1 + ε) * k

/--
Resolved true: for every `k ≥ 3`, Martin's Theorem 1 gives a `k`-term representation of `1` whose
largest denominator is `e k / (e - 1) + O(k log log 3k / log 3k)`; as `e / (e - 1) < e - 1`, for
all large `k` its denominators lie in an interval of width at most `(e - 1 + ε) k`.
erdosproblems.com/286 lists the problem as proved by Croot [Cr01], whose Main Theorem gives, for
infinitely many `k`, the sharper form that Erdős and Graham meant (width `(1 + o(1)) k`; Croot
notes that their 1980 statement misstates it). Source: T. F. Bloom, Erdős Problems, Problem #286,
https://www.erdosproblems.com/286 (status PROVED); P. Erdős and R. L. Graham, Old and new problems
and results in combinatorial number theory (1980), p. 33; resolution: G. Martin, Denser Egyptian
fractions, Acta Arith. 95 (2000), 231-260, Theorem 1; E. S. Croot III, On unit fractions with
denominators in short intervals, Acta Arith. 99 (2001), 99-114, Introduction and Main Theorem.
-/
public theorem_wanted unitFractionsInShortInterval_holds : unitFractionsInShortInterval

end MathlibExt.NumberTheory.EgyptianShortIntervalErdosProblem286Wanted
