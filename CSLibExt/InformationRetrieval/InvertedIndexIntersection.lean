/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.SortedPostingsIntersection

namespace Cslib.InformationRetrieval

/-- Number of tests when each visited pair of heads is tested for equality first,
then for order only on inequality. Each three-way comparison contributes two tests
except an equality branch, which contributes one and emits exactly one element.
Thus the output length counts precisely the saved order tests. -/
@[expose] public def intersectPostingsTests {α : Type*} [LinearOrder α]
    (xs ys : List α) : ℕ :=
  2 * (intersectPostings xs ys).time - (intersectPostings xs ys).ret.length

/-- **Inverted index and sorted postings intersection.** The index lists exactly
the documents containing each term, in strictly increasing order. For strictly
increasing inputs over one linear order, the two-pointer merge returns exactly
their common elements in strictly increasing order. It compares the current heads,
emits and advances both on equality, and otherwise advances the smaller head.
There are at most `xs.length + ys.length - 1` three-way comparisons for nonempty
inputs, and at most twice that many equality/order tests as counted by
`intersectPostingsTests`. Either empty input gives an empty result and zero cost.

`Corpus N τ` uses `Fin N`; document `d` corresponds to the book's number `d.val + 1`.
Its finite term multisets represent finite term sets by membership; a finite set
can be represented by its underlying multiset, and repeated terms do not affect
the index. Input lengths are natural numbers, and subtraction is truncated.

C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*
(Cambridge University Press, 2008), §1.3, Figure 1.6 and the following paragraph,
pp. 10–11. The book gives the linear bound; the exact constant follows because
each comparison advances at least one pointer and the last exhausts an input. -/
public theorem invertedIndex_intersection_guarantee
    {N : ℕ} {τ α : Type*} [DecidableEq τ] [LinearOrder α]
    (corpus : Corpus N τ) (xs ys : List α)
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) :
    (∀ t : τ, (buildIndex corpus t).Pairwise (· < ·) ∧
      ∀ d : Fin N, d ∈ buildIndex corpus t ↔ t ∈ corpus d) ∧
    (intersectPostings xs ys).ret.Pairwise (· < ·) ∧
    (∀ z : α, z ∈ (intersectPostings xs ys).ret ↔ z ∈ xs ∧ z ∈ ys) ∧
    (1 ≤ xs.length → 1 ≤ ys.length →
      (intersectPostings xs ys).time ≤ xs.length + ys.length - 1 ∧
      intersectPostingsTests xs ys ≤ 2 * (xs.length + ys.length - 1)) ∧
    (xs = [] ∨ ys = [] →
      (intersectPostings xs ys).ret = [] ∧
      (intersectPostings xs ys).time = 0 ∧ intersectPostingsTests xs ys = 0) := by
  refine ⟨fun t => ⟨postings_pairwise_lt corpus t, fun d => ?_⟩,
    intersectPostings_pairwise_lt hxs,
    mem_intersectPostings (hxs.imp le_of_lt) (hys.imp le_of_lt),
    fun _ _ => ⟨intersectPostings_time_le xs ys, ?_⟩, ?_⟩
  · simp [buildIndex, postings]
  · have := intersectPostings_time_le xs ys
    unfold intersectPostingsTests
    omega
  · rintro (rfl | rfl) <;> simp [intersectPostingsTests]

end Cslib.InformationRetrieval
