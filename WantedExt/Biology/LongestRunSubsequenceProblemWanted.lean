/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.LongestRunSubsequence

@[expose] public section

namespace WantedExt.Biology.LongestRunSubsequenceProblemWanted

open Cslib.Bioinformatics.LongestRunSubsequence

/-- **Longest Run Subsequence, optimization and decision forms.** Given a finite string
`S : List α`, select a longest run subsequence `R`. The predicate `IsLongestRunSubseq R S`
requires that `R` be a subsequence of `S`, that each symbol have at most one maximal constant
block in `R`, and that every run subsequence of `S` have length at most `R.length`.
By `isRunString_iff_occurrencesContiguous`, the run condition means that equal symbols occur
contiguously in the selected string `R`; occurrences in `S` may be discarded and symbols omitted.

For every integer `k`, the decision problem has a positive answer exactly when
`0 ≤ k ≤ R.length`. Nonnegative queries use `HasRunSubseqOfLength S k.toNat`, which asks for
length exactly `k.toNat`; negative queries are rejected. No finiteness or nonemptiness
assumption on the ambient alphabet is needed, since the input string is finite.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, Sections 1 and 2 (Problem Definition),
https://doi.org/10.48550/arXiv.2011.08119. -/
def_wanted longestRunSubsequence {α : Type*} (S : List α) :
    {R : List α // IsLongestRunSubseq R S ∧
      ∀ k : ℤ, (0 ≤ k ∧ HasRunSubseqOfLength S k.toNat) ↔
        0 ≤ k ∧ k ≤ (R.length : ℤ)}

end WantedExt.Biology.LongestRunSubsequenceProblemWanted

end
