/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Length of a shortest common supersequence

Words over an alphabet `α` are lists `List α`, and a word `S` is a subsequence of a word `R`,
written `S <+ R` (Mathlib's `List.Sublist`), when `S` is obtained from `R` by deleting letters.
A common supersequence of a set `B` of words is a word `R` of which every word of `B` is a
subsequence. `shortestCommonSupersequenceLength B` is the least length of a common supersequence
of `B`.

## Main definitions

* `shortestCommonSupersequenceLength`: the length of a shortest common supersequence of a set
  of words.

## Main results

* `exists_commonSupersequence`: a finite set of words has a common supersequence.
* `not_exists_commonSupersequence_of_infinite`: an infinite set of words has none.
* `shortestCommonSupersequenceLength_le`: the length of every common supersequence bounds it.
* `exists_length_eq_shortestCommonSupersequenceLength`: a finite set of words has a common
  supersequence of exactly that length.
* `length_le_shortestCommonSupersequenceLength`: for a finite set, it is at least the length of
  each of its words.
* `shortestCommonSupersequenceLength_mono`: it grows with the set, among finite sets.
* `shortestCommonSupersequenceLength_empty`, `shortestCommonSupersequenceLength_singleton`: it is
  `0` for the empty set and the length of `S` for `{S}`.
* `shortestCommonSupersequenceLength_of_infinite`: for an infinite set of words it is `0`, by
  Lean's convention for an empty set of lengths.
-/

@[expose] public section

namespace Cslib.Combinatorics.ShortestCommonSupersequence

open scoped List

variable {α : Type*}

/-- **Shortest common supersequence length.** The length of a shortest common supersequence of a
set $B$ of words over an alphabet $\alpha$: the least length of a word $R$ over $\alpha$ such that
every word of $B$ is a subsequence of $R$ (obtained from $R$ by deleting letters). It is $0$ when
$B$ is empty or consists of the empty word, and also, by Lean's convention for an empty set of
lengths, when no word has every word of $B$ as a subsequence, which happens exactly when $B$ is
infinite (`exists_commonSupersequence`, `not_exists_commonSupersequence_of_infinite`). -/
noncomputable def shortestCommonSupersequenceLength (B : Set (List α)) : ℕ :=
  sInf {m | ∃ R : List α, R.length = m ∧ ∀ S ∈ B, S <+ R}

/-- **A finite set of words has a common supersequence.** For a finite set $B$ of words, some
word $R$ has every word of $B$ as a subsequence. -/
theorem exists_commonSupersequence {B : Set (List α)} (hB : B.Finite) :
    ∃ R : List α, ∀ S ∈ B, S <+ R :=
  ⟨hB.toFinset.toList.flatten, fun _ hS =>
    List.sublist_flatten_of_mem (Finset.mem_toList.2 (hB.mem_toFinset.2 hS))⟩

/-- **A common supersequence bounds the shortest one.** If every word of a set $B$ is a
subsequence of a word $R$, then the length of a shortest common supersequence of $B$ is at most
the length of $R$. -/
theorem shortestCommonSupersequenceLength_le {B : Set (List α)} {R : List α}
    (h : ∀ S ∈ B, S <+ R) : shortestCommonSupersequenceLength B ≤ R.length :=
  Nat.sInf_le ⟨R, rfl, h⟩

/-- **A shortest common supersequence exists.** For a finite set $B$ of words, some word $R$ of
which every word of $B$ is a subsequence has length exactly the length of a shortest common
supersequence of $B$. -/
theorem exists_length_eq_shortestCommonSupersequenceLength {B : Set (List α)} (hB : B.Finite) :
    ∃ R : List α, R.length = shortestCommonSupersequenceLength B ∧ ∀ S ∈ B, S <+ R := by
  obtain ⟨R, hR⟩ := exists_commonSupersequence hB
  exact Nat.sInf_mem (s := {m | ∃ R : List α, R.length = m ∧ ∀ S ∈ B, S <+ R}) ⟨_, R, rfl, hR⟩

/-- **The shortest common supersequence is at least as long as each word.** For a finite set $B$
of words and a word $S$ of $B$, the length of $S$ is at most the length of a shortest common
supersequence of $B$. -/
theorem length_le_shortestCommonSupersequenceLength {B : Set (List α)} (hB : B.Finite)
    {S : List α} (hS : S ∈ B) : S.length ≤ shortestCommonSupersequenceLength B := by
  obtain ⟨R, hR, hsub⟩ := exists_length_eq_shortestCommonSupersequenceLength hB
  exact hR ▸ (hsub S hS).length_le

/-- **Monotonicity in the set.** For sets $B \subseteq B'$ of words with $B'$ finite, the length
of a shortest common supersequence of $B$ is at most that of $B'$. -/
theorem shortestCommonSupersequenceLength_mono {B B' : Set (List α)} (h : B ⊆ B')
    (hB' : B'.Finite) :
    shortestCommonSupersequenceLength B ≤ shortestCommonSupersequenceLength B' := by
  obtain ⟨R, hR, hsub⟩ := exists_length_eq_shortestCommonSupersequenceLength hB'
  exact hR ▸ shortestCommonSupersequenceLength_le fun S hS => hsub S (h hS)

/-- **The empty set.** The length of a shortest common supersequence of the empty set of words
is $0$. -/
@[simp]
theorem shortestCommonSupersequenceLength_empty :
    shortestCommonSupersequenceLength (∅ : Set (List α)) = 0 :=
  Nat.eq_zero_of_le_zero (shortestCommonSupersequenceLength_le (R := []) fun _ h => h.elim)

/-- **A single word.** The length of a shortest common supersequence of the set $\{S\}$ is the
length of $S$. -/
@[simp]
theorem shortestCommonSupersequenceLength_singleton (S : List α) :
    shortestCommonSupersequenceLength ({S} : Set (List α)) = S.length :=
  le_antisymm (shortestCommonSupersequenceLength_le fun _ h => h ▸ List.Sublist.refl _)
    (length_le_shortestCommonSupersequenceLength (Set.finite_singleton S) rfl)

/-- **An infinite set of words has no common supersequence.** For an infinite set $B$ of words,
no word $R$ has every word of $B$ as a subsequence. -/
theorem not_exists_commonSupersequence_of_infinite {B : Set (List α)} (hB : B.Infinite) :
    ¬ ∃ R : List α, ∀ S ∈ B, S <+ R := fun ⟨R, hR⟩ =>
  hB ((R.sublists.finite_toSet).subset fun S hS => List.mem_sublists.2 (hR S hS))

/-- **Infinite sets.** For an infinite set $B$ of words, the length of a shortest common
supersequence of $B$, as defined here, is $0$: no word has every word of $B$ as a subsequence
(`not_exists_commonSupersequence_of_infinite`), so the set of lengths of common supersequences is
empty, and its least element is taken to be $0$ by Lean's convention for an empty set of
lengths. -/
theorem shortestCommonSupersequenceLength_of_infinite {B : Set (List α)} (hB : B.Infinite) :
    shortestCommonSupersequenceLength B = 0 :=
  Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem fun _ ⟨R, _, hR⟩ =>
    not_exists_commonSupersequence_of_infinite hB ⟨R, hR⟩))

end Cslib.Combinatorics.ShortestCommonSupersequence
