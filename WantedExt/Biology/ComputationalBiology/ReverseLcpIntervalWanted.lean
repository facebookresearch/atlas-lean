/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Reverse lcp-intervals in affix arrays

Meyer, Kurtz, Backofen, Will and Beckstette (2011) index an RNA sequence `S` for
sequence-structure pattern search with *affix arrays*: the suffix array and LCP table of `S`
(forward table) and of its reverse `S⁻¹` (reverse table), each with a terminator `#` larger
than every character, plus affix links between the tables. A bidirectional search keeps the
current match as an interval in either table: extending the match to the right refines an
interval in the forward table, and switching direction follows the affix link and refines in
the reverse table, so a stem-loop pattern matches its loop first and then each base pair by
two consecutive extensions in opposite directions.

An `l`-`[i..j]` suffix-interval satisfies `lcp[i] < l`, `lcp[j+1] < l` and `lcp[k] ≥ l` for
`i < k ≤ j`; it is an lcp-interval when moreover `i < j` and `lcp[k] = l` for some
`i < k ≤ j`. Its suffixes share the length-`l` prefix `δ`, which occurs exactly at the
interval's positions.

* Lemma 1: every lcp-interval `q = l`-`[i..j]` has exactly one reverse interval
  `q⁻¹ = l'`-`[i'..j']` in the reverse table, with `l' ≥ l`, its length-`l` common prefix
  equal to the reverse of `δ`, and `j - i = j' - i'` (the same number of occurrences).
* Lemma 2: if `l' = l` then `(q⁻¹)⁻¹ = q`; if `l' > l` then `(q⁻¹)⁻¹ ≠ q`.

The page fixes the RNA alphabet `{A,C,G,U}`; the lemmas hold for any linearly ordered
alphabet and are stated here generally, reusing
`Cslib.Algorithms.Lean.SuffixArray.suffixArray` and `.lcpArray`. Ranks are `0`-based (the
paper's `lcp[k]`, the LCP of the suffixes at ranks `k - 1` and `k`, is `(lcpArray t)[k-1]`),
and the edge ranks carry no boundary constraint (the paper's sentinel entries).

Sources: F. Meyer, S. Kurtz, R. Backofen, S. Will, M. Beckstette, "Structator: fast
index-based search for RNA sequence-structure patterns", BMC Bioinformatics 12 (2011) 214,
doi:10.1186/1471-2105-12-214, Lemmas 1–2.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ReverseLcpIntervalWanted

open Cslib.Algorithms.Lean.SuffixArray (suffix suffixArray lcpArray)

/-- A rank interval with an lcp value: the `l`-`[i..j]` of the source, with `0`-based ranks
into `suffixArray`. -/
structure SAInterval where
  /-- The lcp value `l`. -/
  lcp : ℕ
  /-- The first rank `i`. -/
  lo : ℕ
  /-- The last rank `j`. -/
  hi : ℕ

/-- **Suffix-interval.** `l`-`[i..j]` is a suffix-interval of `t` when `i ≤ j` are ranks of `t`,
the LCP values just outside `[i..j]` are below `l` (no constraint at either edge of the
table), and every LCP value strictly inside is at least `l`. Here `(lcpArray t)[k-1]` is the
source's `lcp[k]`, the LCP length of the suffixes at ranks `k - 1` and `k`. -/
def IsSuffixInterval {α : Type*} [LinearOrder α] (t : List α) (q : SAInterval) : Prop :=
  q.lo ≤ q.hi ∧
    q.hi < t.length ∧
    (q.lo = 0 ∨ (lcpArray t).getD (q.lo - 1) 0 < q.lcp) ∧
    (q.hi + 1 = t.length ∨ (lcpArray t).getD q.hi 0 < q.lcp) ∧
    ∀ k, q.lo < k → k ≤ q.hi → q.lcp ≤ (lcpArray t).getD (k - 1) 0

/-- **Lcp-interval.** `l`-`[i..j]` is an lcp-interval of `t` when it is a suffix-interval with
`i < j` and some strictly interior LCP value equal to `l`. -/
def IsLcpInterval {α : Type*} [LinearOrder α] (t : List α) (q : SAInterval) : Prop :=
  IsSuffixInterval t q ∧
    q.lo < q.hi ∧
    ∃ k, q.lo < k ∧ k ≤ q.hi ∧ (lcpArray t).getD (k - 1) 0 = q.lcp

/-- The shared prefix `δ` of an interval: the first `l` letters of the suffix at rank `i`. -/
def commonPrefix {α : Type*} [LinearOrder α] (t : List α) (q : SAInterval) : List α :=
  (suffix t ((suffixArray t).getD q.lo 0)).take q.lcp

/-- The **reverse-interval** relation: `q'` in `t₂` is a reverse interval of `q` in `t₁` when
both are lcp-intervals, `l ≤ l'`, the first `l` letters of the common prefix of `q'` are the
reverse of the common prefix of `q`, and both intervals have the same width. -/
def IsReverseInterval {α : Type*} [LinearOrder α] (t₁ t₂ : List α)
    (q q' : SAInterval) : Prop :=
  IsLcpInterval t₁ q ∧
    IsLcpInterval t₂ q' ∧
    q.lcp ≤ q'.lcp ∧
    (commonPrefix t₂ q').take q.lcp = (commonPrefix t₁ q).reverse ∧
    q.hi - q.lo = q'.hi - q'.lo

/-- **Reverse lcp-intervals in affix arrays** (Meyer, Kurtz, Backofen, Will and Beckstette 2011,
Lemmas 1–2): for a sequence `S` over a linearly ordered alphabet with a terminator `sep`
larger than every character, writing `Sf = S ++ [sep]` for the forward text and
`Sr = S.reverse ++ [sep]` for the reverse text, every lcp-interval in either table has
exactly one reverse interval in the other table (Lemma 1 in both directions), and reversing
twice returns to the start exactly when the reverse interval keeps the same lcp value
(Lemma 2).

Source: Meyer et al. (2011), Lemmas 1–2. -/
public theorem_wanted reverse_lcp_interval_spec {α : Type*} [LinearOrder α]
    (S : List α) (sep : α) (hsep : ∀ a ∈ S, a < sep) :
    (∀ q, IsLcpInterval (S ++ [sep]) q →
      ∃! q', IsReverseInterval (S ++ [sep]) (S.reverse ++ [sep]) q q') ∧
    (∀ q', IsLcpInterval (S.reverse ++ [sep]) q' →
      ∃! q, IsReverseInterval (S.reverse ++ [sep]) (S ++ [sep]) q' q) ∧
    (∀ q q' q'', IsReverseInterval (S ++ [sep]) (S.reverse ++ [sep]) q q' →
      IsReverseInterval (S.reverse ++ [sep]) (S ++ [sep]) q' q'' →
      (q'' = q ↔ q'.lcp = q.lcp))

end WantedExt.Biology.ComputationalBiology.ReverseLcpIntervalWanted
