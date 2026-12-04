/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.LongestRunSubsequence
public import Mathlib.Computability.Partrec

/-!
# Complexity of the longest run subsequence problem

Strings, run subsequences and the decision form `HasRunSubseqOfLength S k` of Longest Run
Subsequence (LRS) are those of `Domains.Biology.ComputationalBiology.LongestRunSubsequence`.
Complexity is stated with the repository's frameworks: decision problems on bitstrings, read
through the canonical bitstring encoding (`lrsDec` is LRS over the symbols `ℕ`), NP-hardness
`Cslib.Complexity.NPHard` (every problem in NP reduces to it by a polynomial-time many-one
reduction), and polynomial time `IsPolyTime`. Fixed-parameter time is written in the padded form
of `FPTTime` from `WantedExt.Complexity.KeyTheorems.ParameterizedWanted`: polynomial time on the
input padded with `f(p)` entries `true`, for a computable function `f` of the parameter `p`.

## Statements

* `lrsDec_npHard_and_fpt`: `lrsDec` is NP-hard, and LRS is decided in fixed-parameter time with
  the number of distinct symbols of the input string as parameter.
* `isPolyTime_lrsKernel`: the kernelization map `lrsKernel` on pairs `(S, k)` with `S : List ℕ`
  is polynomial-time computable; its size and equivalence properties are `lrsKernel_spec`.

Source: S. Schrinner, M. Goel, M. Wulfert, P. Spohr, K. Schneeberger and G. W. Klau, "The
longest run subsequence problem", 20th International Workshop on Algorithms in Bioinformatics
(WABI 2020), LIPIcs 172, 6:1–6:13, doi:10.4230/LIPIcs.WABI.2020.6, Theorem 1 and Section 4.3;
R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results",
32nd Annual Symposium on Combinatorial Pattern Matching (CPM 2021), LIPIcs 191, 14:1–14:15,
doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 1 and Section 2 (Parameterized
Complexity, and Observation 6 with its proof).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.LongestRunSubsequenceWanted

open Domains.Biology.ComputationalBiology.LongestRunSubsequence
open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

/-- **NP-hardness and alphabet-size tractability of longest run subsequence.** The decision
problem `lrsDec`, which accepts the bitstrings that decode to a pair `(S, k)` of a string
`S : List ℕ` and a number `k : ℕ` such that `S` has a run subsequence of length `k`, is NP-hard
(`Cslib.Complexity.NPHard`: every decision problem in NP has a polynomial-time many-one
reduction to `lrsDec`). Moreover LRS is fixed-parameter tractable with the number
`S.toFinset.card` of distinct symbols of the input string `S` as parameter: there are a
computable function `f : ℕ → ℕ` and a polynomial-time computable function `A` (`IsPolyTime`)
from pairs of bitstrings to booleans such that, for every string `S : List ℕ` and every
`k : ℕ`, `A (bitEncode (S, k), List.replicate (f S.toFinset.card) true)` equals
`decide (HasRunSubseqOfLength S k)`. This is the padded form of fixed-parameter time of
`FPTTime`, with the bitstring `bitEncode (S, k)` and the parameter `S.toFinset.card`.

The decision version dLRS of Schrinner et al. asks for a run subsequence of length at least
`k`; by `hasRunSubseqOfLength_iff_exists_le` this is the same question.

Source: S. Schrinner, M. Goel, M. Wulfert, P. Spohr, K. Schneeberger and G. W. Klau, "The
longest run subsequence problem", WABI 2020, LIPIcs 172, 6:1–6:13,
doi:10.4230/LIPIcs.WABI.2020.6, Theorem 1 (dLRS is NP-complete) and Section 4.3 (dynamic
program, fixed-parameter tractable in the alphabet size); R. Dondi and F. Sikora, "The longest
run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15,
doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 1. -/
theorem_wanted lrsDec_npHard_and_fpt :
    Cslib.Complexity.NPHard lrsDec ∧
      ∃ f : ℕ → ℕ, Computable f ∧ ∃ A : List Bool × List Bool → Bool, IsPolyTime A ∧
        ∀ (S : List ℕ) (k : ℕ),
          A (bitEncode (S, k), List.replicate (f S.toFinset.card) true) =
            decide (HasRunSubseqOfLength S k)

/-- **Polynomial-time computability of the run-subsequence kernel.** The map that sends a pair
`(S, k)` of a string `S : List ℕ` and a number `k : ℕ` to `lrsKernel S k` is polynomial-time
computable with respect to the canonical bitstring encodings (`IsPolyTime`). This is the
running-time part of the definition of a kernel; the equivalence of the instances and the
bounds `S'.length ≤ k ^ 2` and `k' ≤ k` on `(S', k') = lrsKernel S k` are `lrsKernel_spec`.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14
(arXiv:2011.08119v2), Section 2, Parameterized Complexity (a kernel is a polynomial-time
computable function) and Observation 6 with its proof. -/
theorem_wanted isPolyTime_lrsKernel :
    IsPolyTime (fun p : List ℕ × ℕ => lrsKernel p.1 p.2)

end WantedExt.Biology.ComputationalBiology.LongestRunSubsequenceWanted

end
