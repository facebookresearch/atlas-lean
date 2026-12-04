/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod

/-!
# Maximally spanning seeds and binary seeding

This module formalizes the seeding stage of the aligner of M. Schmidt, K. Heese and A. Kutzner.
A seed of a query `Q` and a reference `R`, lists over a type `α`, is a triple `(q, r, l)` with
`l ≥ 1` and `q + l ≤ |Q|` such that the window `Q[q, q + l)` equals `R[r, r + l)`; positions start
at `0`. Three properties of a set `S` of seeds are defined through query positions: fully covering,
non-enclosed and maximally spanning, the last through `S.begin`, the least query start `q`, and
`S.end`, the greatest query end `q + l`, of the elements of `S`.

The procedure starts at a query position `i` with the occurrences of `Q[i]` in `R`, extends
maximally backwards and then maximally forwards, then again from `i` maximally forwards and then
maximally backwards, and returns the union of the two seed sets, each over one query interval.
Binary seeding runs the procedure at the midpoint of a query interval and recurses on the parts of
the interval to the left and to the right of the span of the two extension intervals.

## Index model

The source assumes a full-text index (an FMD-index) whose backward and forward extensions of an
implicitly represented occurrence set take constant time. That index is not modelled: occurrence
sets are explicit lists of offsets, such as the occurrences `occurrences s R` of a pattern `s` from
`Cslib.Algorithms.Lean.StringMatching`, the index operations are `extendBackward` and
`extendForward` on these lists, and no running time is stated.

## Conventions

* `S.begin` and `S.end` (`seedsBegin` and `seedsEnd`) are `0` for the empty set.
* Non-enclosure counts every other triple of the set, so another seed over the same query interval
  encloses a seed.
* Binary seeding recurses on the span of the two extension intervals (`maximallySpanningSpan`),
  from the start reached by extending backwards first to the end reached by extending forwards
  first. The span always contains the midpoint and equals `(S.begin, S.end)` whenever the seeds `S`
  found at the midpoint are nonempty.

## Main definitions

* `Seed`, `IsSeed`, `Seed.Covers` and `seeds`: seed triples, seeds of a query and a reference, the
  query positions a seed covers, and the finite set of all seeds.
* `IsFullyCovering`, `IsNonEnclosed`, `seedsBegin`, `seedsEnd` and `IsMaximallySpanning`: the three
  properties of seed sets and the outmost query positions they use.
* `extendBackward`, `extendForward`, `startOccurrences`, `maxBackward`, `extendForwardWhile` and
  `maxForward`: the index operations on occurrence lists and maximal extensions.
* `backwardForward`, `forwardBackward`, `seedsOf`, `maximallySpanning` and
  `maximallySpanningSpan`: the procedure at a query position.
* `binarySeeding` and `BinarySeedingCall`: binary seeding and its recursive calls.

## Main results

* `isMaximallySpanning_maximallySpanning` (Corollary 1): the procedure returns a maximally spanning
  set of seeds.
* `eq_of_mem_maximallySpanning_of_le` and `isNonEnclosed_of_mem_maximallySpanning`: a seed that
  encloses a seed of the procedure has the same query interval.
* `maximallySpanning_nonempty_iff`: the procedure returns seeds exactly when `i < |Q|` and `Q[i]`
  occurs in `R`.
* `maximallySpanningSpan_eq_min_max` and `seedsBegin_seedsEnd_maximallySpanning`: the span is the
  least start and the greatest end of the two extension intervals, and `(S.begin, S.end)` for a
  nonempty output `S`.
* `isFullyCovering_binarySeeding` and `isSeed_of_mem_binarySeeding`: binary seeding on the whole
  query returns a fully covering set of seeds when every character of `Q` occurs in `R`.
* `wellFounded_binarySeedingCall` (Corollary 2) and `binarySeeding_remainders_lt`: binary seeding
  terminates, since both remainders are shorter than the interval.
* `mem_of_isFullyCovering`: a fully covering set of seeds exists only if every character of `Q`
  occurs in `R`.
* `mem_extendBackward_occurrences` and `mem_extendForward_occurrences`: the members of the
  extensions of the occurrence list of a pattern are the occurrences of the extended pattern.

## References

* M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed
  processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (Corollaries 1 and 2),
  and Supplementary Notes 3 and 4. https://doi.org/10.1038/s41467-019-09977-2
-/

namespace Domains.Biology.ComputationalBiology.MaximallySpanningSeeds

open Cslib.Algorithms.Lean.StringMatching

@[expose] public section

variable {α : Type*}

/-- **Seed triples.** A seed is a triple `(q, r, l)` of natural numbers: a start `q` on the query, a
start `r` on the reference and a length `l`. Positions start at `0`; `IsSeed` says when a triple is
a seed of a query and a reference.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
structure Seed where
  /-- The start of the seed on the query. -/
  q : ℕ
  /-- The start of the seed on the reference. -/
  r : ℕ
  /-- The length of the seed. -/
  l : ℕ
  deriving DecidableEq, Repr

/-- **Seeds of a query and a reference.** For a query `Q` and a reference `R`, lists over `α`, a
triple `s = (q, r, l)` is a seed when `l ≥ 1`, `q + l ≤ |Q|` and the window `Q[q, q + l)`, the list
`Q.extract q (q + l)`, matches `R` at the offset `r` (`MatchAt`): then `r + l ≤ |R|` and
`R[r, r + l) = Q[q, q + l)`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
def IsSeed (Q R : List α) (s : Seed) : Prop :=
  0 < s.l ∧ s.q + s.l ≤ Q.length ∧ MatchAt (Q.extract s.q (s.q + s.l)) R s.r

/-- **Deciding seeds.** Over a type with decidable equality, whether a triple is a seed of `Q` and
`R` is decidable, clause by clause.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
instance decidableIsSeed [DecidableEq α] (Q R : List α) : DecidablePred (IsSeed Q R) :=
  fun s => by unfold IsSeed; infer_instance

/-- **Coverage of a query position.** A triple `s = (q, r, l)` covers the query position `i` when
`q ≤ i < q + l`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
def Seed.Covers (s : Seed) (i : ℕ) : Prop :=
  s.q ≤ i ∧ i < s.q + s.l

/-- **Deciding coverage.** Whether a triple covers a query position is decidable.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
instance decidableCovers (s : Seed) (i : ℕ) : Decidable (s.Covers i) := by
  unfold Seed.Covers; infer_instance

/-- **Fully covering seed sets.** A finite set `S` of triples is fully covering for the query `Q`
when every query position `i < |Q|` is covered by some element of `S` (`Seed.Covers`).

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
def IsFullyCovering (Q : List α) (S : Finset Seed) : Prop :=
  ∀ i < Q.length, ∃ s ∈ S, s.Covers i

/-- **Deciding full coverage.** Whether a finite set of triples is fully covering for a query is
decidable.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
instance decidableIsFullyCovering (Q : List α) (S : Finset Seed) :
    Decidable (IsFullyCovering Q S) := by
  unfold IsFullyCovering; infer_instance

/-- **Non-enclosed seeds.** A triple `s = (q, r, l)` is non-enclosed in a finite set `S` of triples
when no element `s' = (q', r', l')` of `S` other than `s` itself satisfies
`q' ≤ q < q + l ≤ q' + l'`. In particular `s` is not non-enclosed in `S` when `l ≥ 1` and `S` holds
another triple with the same `q` and `l` as `s`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
def IsNonEnclosed (S : Finset Seed) (s : Seed) : Prop :=
  ∀ s' ∈ S, s' ≠ s → ¬ (s'.q ≤ s.q ∧ s.q < s.q + s.l ∧ s.q + s.l ≤ s'.q + s'.l)

/-- **Deciding non-enclosure.** Whether a triple is non-enclosed in a finite set of triples is
decidable.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
instance decidableIsNonEnclosed (S : Finset Seed) (s : Seed) : Decidable (IsNonEnclosed S s) := by
  unfold IsNonEnclosed; infer_instance

/-- **Leftmost query start of a seed set.** For a nonempty finite set `S` of triples, `S.begin` is
the least query start `q` of an element of `S`; for the empty set the value is `0`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
def seedsBegin (S : Finset Seed) : ℕ :=
  if h : S.Nonempty then S.inf' h Seed.q else 0

/-- **Rightmost query end of a seed set.** `S.end` is the greatest query end `q + l` of an element
of the finite set `S` of triples, and `0` for the empty set.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
def seedsEnd (S : Finset Seed) : ℕ :=
  S.sup fun s => s.q + s.l

/-- **All seeds of a query and a reference.** The finite set of the seeds of `Q` and `R` (`IsSeed`).
Every seed has `q < |Q|`, `r < |R|` and `l ≤ |Q|`, so the set is cut out of these ranges;
`mem_seeds_iff` states that its elements are exactly the seeds.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
def seeds [DecidableEq α] (Q R : List α) : Finset Seed :=
  ((Finset.range Q.length ×ˢ Finset.range R.length ×ˢ Finset.range (Q.length + 1)).filter
    fun x => IsSeed Q R ⟨x.1, x.2.1, x.2.2⟩).image fun x => ⟨x.1, x.2.1, x.2.2⟩

/-- **Maximally spanning seed sets.** A finite set `S` of triples is maximally spanning for the
query position `i` when every element of `S` covers `i` and every seed `s'` of `Q` and `R` (an
element of `seeds Q R`) that covers `i` satisfies `S.begin ≤ s'.q` and `s'.q + s'.l ≤ S.end`: no
seed covering `i` starts before `S.begin` or ends after `S.end`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
def IsMaximallySpanning [DecidableEq α] (Q R : List α) (i : ℕ) (S : Finset Seed) : Prop :=
  (∀ s ∈ S, s.Covers i) ∧
    ∀ s' ∈ seeds Q R, s'.Covers i → seedsBegin S ≤ s'.q ∧ s'.q + s'.l ≤ seedsEnd S

/-- **Deciding maximal spanning.** Over a type with decidable equality, whether a finite set of
triples is maximally spanning for a query position is decidable.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
instance decidableIsMaximallySpanning [DecidableEq α] (Q R : List α) (i : ℕ) (S : Finset Seed) :
    Decidable (IsMaximallySpanning Q R i S) := by
  unfold IsMaximallySpanning; infer_instance

section Procedure

variable [DecidableEq α]

/-- **Backward extension of an occurrence list.** The index operation that extends a pattern by one
character on its left, on explicit occurrence lists: from a list `O` of offsets in the reference
`R`, keep the offsets `r > 0` with `R[r - 1] = c` and replace each by `r - 1`. Applied to the
occurrences of a pattern `s` it gives the occurrences of `c :: s`
(`mem_extendBackward_occurrences`).

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (the index functions
and their extensions). https://doi.org/10.1038/s41467-019-09977-2 -/
def extendBackward (R : List α) (c : α) (O : List ℕ) : List ℕ :=
  (O.filter fun r => decide (0 < r ∧ R[r - 1]? = some c)).map (· - 1)

/-- **Forward extension of an occurrence list.** The index operation that extends a pattern of
length `n` by one character on its right, on explicit occurrence lists: keep the offsets `r` of `O`
with `R[r + n] = c`. Applied to the occurrences of a pattern `s`, with `n = |s|`, it gives the
occurrences of `s ++ [c]` (`mem_extendForward_occurrences`).

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (the index functions
and their extensions). https://doi.org/10.1038/s41467-019-09977-2 -/
def extendForward (R : List α) (c : α) (n : ℕ) (O : List ℕ) : List ℕ :=
  O.filter fun r => decide (R[r + n]? = some c)

/-- **Maximal backward extension.** From a query start `b` and an occurrence list `O`, extend by the
query characters `Q[b - 1]`, `Q[b - 2]`, …, `Q[0]` in turn with `extendBackward` while the extension
is nonempty. The extension stops at the start `0`, at a character whose extension is empty, which is
then not applied, or at once when `b - 1 ≥ |Q|`; the result is the final start and occurrence list.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Maximally
spanning seeds") and Supplementary Note 3. https://doi.org/10.1038/s41467-019-09977-2 -/
def maxBackward (Q R : List α) : ℕ → List ℕ → ℕ × List ℕ
  | 0, O => (0, O)
  | b + 1, O =>
    match Q[b]? with
    | some c =>
      if (extendBackward R c O).isEmpty then (b + 1, O)
      else maxBackward Q R b (extendBackward R c O)
    | none => (b + 1, O)

/-- **Forward extension by a list of characters.** For a query start `b`, extend an occurrence list
`O` of a pattern that ends at the query position `e` by the characters of `cs` in turn with
`extendForward`, with the pattern length `e - b` at each step, while the extension is nonempty; a
character whose extension is empty stops the extension and is not applied. The result is the final
end and occurrence list.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Maximally
spanning seeds") and Supplementary Note 3. https://doi.org/10.1038/s41467-019-09977-2 -/
def extendForwardWhile (R : List α) (b : ℕ) : List α → ℕ → List ℕ → ℕ × List ℕ
  | [], e, O => (e, O)
  | c :: cs, e, O =>
    if (extendForward R c (e - b) O).isEmpty then (e, O)
    else extendForwardWhile R b cs (e + 1) (extendForward R c (e - b) O)

/-- **Maximal forward extension.** From the query interval `[b, e)` and an occurrence list `O`,
extend by the query characters `Q[e]`, `Q[e + 1]`, … in turn (`extendForwardWhile` on `Q.drop e`)
while the extension is nonempty, stopping at the end of `Q` at the latest.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Maximally
spanning seeds") and Supplementary Note 3. https://doi.org/10.1038/s41467-019-09977-2 -/
def maxForward (Q R : List α) (b e : ℕ) (O : List ℕ) : ℕ × List ℕ :=
  extendForwardWhile R b (Q.drop e) e O

/-- **Occurrences of the character at a query position.** The start of the procedure at the query
position `i`: the occurrences of the one-letter pattern `[Q[i]]` in `R` when `i < |Q|`, and the
empty list otherwise.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Maximally
spanning seeds") and Supplementary Note 3. https://doi.org/10.1038/s41467-019-09977-2 -/
def startOccurrences (Q R : List α) (i : ℕ) : List ℕ :=
  match Q[i]? with
  | some c => occurrences [c] R
  | none => []

/-- **Backward, then forward.** From the query position `i` and the list `startOccurrences Q R i`,
extend maximally backwards (`maxBackward`) and then maximally forwards (`maxForward`); the result is
the start `b`, the end `e` and the final occurrence list.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Maximally
spanning seeds") and Supplementary Note 3. https://doi.org/10.1038/s41467-019-09977-2 -/
def backwardForward (Q R : List α) (i : ℕ) : ℕ × ℕ × List ℕ :=
  let x := maxBackward Q R i (startOccurrences Q R i)
  let y := maxForward Q R x.1 (i + 1) x.2
  (x.1, y.1, y.2)

/-- **Forward, then backward.** From the query position `i` and the list `startOccurrences Q R i`,
extend maximally forwards (`maxForward`) and then maximally backwards (`maxBackward`); the result is
the start `b`, the end `e` and the final occurrence list.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Maximally
spanning seeds") and Supplementary Note 3. https://doi.org/10.1038/s41467-019-09977-2 -/
def forwardBackward (Q R : List α) (i : ℕ) : ℕ × ℕ × List ℕ :=
  let y := maxForward Q R i (i + 1) (startOccurrences Q R i)
  let x := maxBackward Q R i y.2
  (x.1, y.1, x.2)

/-- **Seeds over one query interval.** The triples `(b, r, e - b)` for the offsets `r` in `O`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
def seedsOf (b e : ℕ) (O : List ℕ) : Finset Seed :=
  (O.map fun r => (⟨b, r, e - b⟩ : Seed)).toFinset

/-- **Maximally spanning seeds at a query position.** The output of the procedure at the query
position `i`: the triples over the interval reached by extending backwards and then forwards
(`backwardForward`), together with those over the interval reached by extending forwards and then
backwards (`forwardBackward`), each with the reference offsets of the final occurrence list.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Maximally
spanning seeds") and Supplementary Note 3. https://doi.org/10.1038/s41467-019-09977-2 -/
def maximallySpanning (Q R : List α) (i : ℕ) : Finset Seed :=
  seedsOf (backwardForward Q R i).1 (backwardForward Q R i).2.1 (backwardForward Q R i).2.2 ∪
    seedsOf (forwardBackward Q R i).1 (forwardBackward Q R i).2.1 (forwardBackward Q R i).2.2

/-- **Span of the two extensions.** The start reached at the position `i` by extending backwards
first and the end reached by extending forwards first. These are the least start and the greatest
end of the two query intervals of the procedure (`maximallySpanningSpan_eq_min_max`); the span
contains `i` (`maximallySpanningSpan_fst_le`, `lt_maximallySpanningSpan_snd`) and equals
`(S.begin, S.end)` for the output `S` whenever `S` is nonempty
(`seedsBegin_seedsEnd_maximallySpanning`).

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Binary
seeding") and Supplementary Note 4. https://doi.org/10.1038/s41467-019-09977-2 -/
def maximallySpanningSpan (Q R : List α) (i : ℕ) : ℕ × ℕ :=
  ((backwardForward Q R i).1, (forwardBackward Q R i).2.1)

/-- **Backward extension never moves right.** The start returned by `maxBackward Q R b O` is at most
`b`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Maximally
spanning seeds") and Supplementary Note 3. https://doi.org/10.1038/s41467-019-09977-2 -/
theorem maxBackward_fst_le (Q R : List α) : ∀ (b : ℕ) (O : List ℕ), (maxBackward Q R b O).1 ≤ b
  | 0, O => le_rfl
  | b + 1, O => by
    simp only [maxBackward]
    split
    · split
      · exact le_rfl
      · exact (maxBackward_fst_le Q R b _).trans (Nat.le_succ b)
    · exact le_rfl

/-- **Forward extension never moves left.** The end returned by `extendForwardWhile R b cs e O` is
at least `e`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Maximally
spanning seeds") and Supplementary Note 3. https://doi.org/10.1038/s41467-019-09977-2 -/
theorem le_extendForwardWhile_fst (R : List α) (b : ℕ) :
    ∀ (cs : List α) (e : ℕ) (O : List ℕ), e ≤ (extendForwardWhile R b cs e O).1
  | [], e, O => le_rfl
  | c :: cs, e, O => by
    simp only [extendForwardWhile]
    split
    · exact le_rfl
    · exact (Nat.le_succ e).trans (le_extendForwardWhile_fst R b cs (e + 1) _)

/-- **The span starts at or before the position.** The first component of
`maximallySpanningSpan Q R i` is at most `i`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", Corollary 2 and its
proof. https://doi.org/10.1038/s41467-019-09977-2 -/
theorem maximallySpanningSpan_fst_le (Q R : List α) (i : ℕ) :
    (maximallySpanningSpan Q R i).1 ≤ i :=
  maxBackward_fst_le Q R i _

/-- **The span ends after the position.** The second component of `maximallySpanningSpan Q R i` is
greater than `i`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", Corollary 2 and its
proof. https://doi.org/10.1038/s41467-019-09977-2 -/
theorem lt_maximallySpanningSpan_snd (Q R : List α) (i : ℕ) :
    i < (maximallySpanningSpan Q R i).2 :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (le_extendForwardWhile_fst R _ _ _ _)

/-- **Binary seeding.** Binary seeding on the query interval `[b, e)` is empty when `e ≤ b`.
Otherwise, with `p = ⌊(b + e) / 2⌋` and `(p₁, p₂) = maximallySpanningSpan Q R p`, it is the union of
the maximally spanning seeds at `p` and of binary seeding on `[b, p₁)` and on `[p₂, e)`. On the
whole query the interval is `[0, |Q|)`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Binary
seeding") and Supplementary Note 4. https://doi.org/10.1038/s41467-019-09977-2 -/
def binarySeeding (Q R : List α) (b e : ℕ) : Finset Seed :=
  if h : b < e then
    maximallySpanning Q R ((b + e) / 2) ∪
      binarySeeding Q R b (maximallySpanningSpan Q R ((b + e) / 2)).1 ∪
      binarySeeding Q R (maximallySpanningSpan Q R ((b + e) / 2)).2 e
  else ∅
termination_by e - b
decreasing_by
  · have := maximallySpanningSpan_fst_le Q R ((b + e) / 2)
    omega
  · have := lt_maximallySpanningSpan_snd Q R ((b + e) / 2)
    omega

end Procedure

/-! ### Windows of a list and matches -/

section Windows

variable {Q R : List α}

private theorem length_extract_of_le {b e : ℕ} (he : e ≤ Q.length) :
    (Q.extract b e).length = e - b := by
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
  omega

private theorem getElem?_extract' {b e k : ℕ} :
    (Q.extract b e)[k]? = if k < e - b then Q[b + k]? else none := by
  simp only [List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop]

private theorem matchAt_extract_iff {b e r : ℕ} (he : e ≤ Q.length) :
    MatchAt (Q.extract b e) R r ↔
      r + (e - b) ≤ R.length ∧ ∀ k < e - b, R[r + k]? = Q[b + k]? := by
  have hlen := length_extract_of_le (b := b) he
  rw [matchAt_iff, List.prefix_iff_getElem?]
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨?_, fun k hk => ?_⟩
    · rcases Nat.eq_zero_or_pos (e - b) with h0 | h0
      · omega
      · have h' := h (e - b - 1) (by omega)
        rw [List.getElem?_drop] at h'
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h'
        omega
    · have h' := h k (by omega)
      rw [List.getElem?_drop] at h'
      rw [h', ← List.getElem?_eq_getElem, getElem?_extract']
      simp [hk]
  · rintro ⟨hr, h⟩
    refine ⟨by omega, fun k hk => ?_⟩
    rw [List.getElem?_drop, h k (by omega), ← List.getElem?_eq_getElem, getElem?_extract']
    simp [show k < e - b by omega]

private theorem matchAt_cons_iff {c : α} {s : List α} {r : ℕ} :
    MatchAt (c :: s) R r ↔ R[r]? = some c ∧ MatchAt s R (r + 1) := by
  simp only [matchAt_iff]
  constructor
  · rintro ⟨hr, h⟩
    have hlt : r < R.length := by
      have := h.length_le
      simp only [List.length_cons, List.length_drop] at this
      omega
    rw [List.drop_eq_getElem_cons hlt, List.cons_prefix_cons] at h
    exact ⟨by rw [List.getElem?_eq_getElem hlt, h.1], hlt, h.2⟩
  · rintro ⟨h1, -, h2⟩
    obtain ⟨hlt, hc⟩ := List.getElem?_eq_some_iff.mp h1
    refine ⟨hlt.le, ?_⟩
    rw [List.drop_eq_getElem_cons hlt, List.cons_prefix_cons]
    exact ⟨hc.symm, h2⟩

private theorem matchAt_append_singleton_iff {c : α} {s : List α} {r : ℕ} :
    MatchAt (s ++ [c]) R r ↔ MatchAt s R r ∧ R[r + s.length]? = some c := by
  simp only [matchAt_iff, List.prefix_iff_getElem?, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨⟨hr, fun i hi => ?_⟩, ?_⟩
    · rw [h i (by omega), List.getElem_append_left hi]
    · rw [← List.getElem?_drop, h s.length (by omega), List.getElem_append_right (le_refl _)]
      simp
  · rintro ⟨⟨hr, h⟩, hc⟩
    refine ⟨hr, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i s.length with hi' | hi'
    · rw [h i hi', List.getElem_append_left hi']
    · obtain rfl : i = s.length := by omega
      rw [List.getElem?_drop, hc, List.getElem_append_right (le_refl _)]
      simp

private theorem extract_eq_cons {b e : ℕ} (hbe : b < e) (hb : b < Q.length) :
    Q.extract b e = Q[b] :: Q.extract (b + 1) e := by
  simp only [List.extract_eq_take_drop]
  rw [List.drop_eq_getElem_cons hb, show e - b = e - (b + 1) + 1 by omega, List.take_succ_cons]

private theorem extract_succ_eq_append {b e : ℕ} (hbe : b ≤ e) (he : e < Q.length) :
    Q.extract b (e + 1) = Q.extract b e ++ [Q[e]] := by
  simp only [List.extract_eq_take_drop]
  rw [show e + 1 - b = e - b + 1 by omega, List.take_add_one, List.getElem?_drop,
    show b + (e - b) = e by omega, List.getElem?_eq_getElem he]
  rfl

private theorem extract_self_succ {i : ℕ} (hi : i < Q.length) : Q.extract i (i + 1) = [Q[i]] := by
  rw [extract_eq_cons (Nat.lt_succ_self i) hi]
  simp [List.extract_eq_take_drop]

private theorem exists_matchAt_extract_mono {b e b' e' : ℕ} (hb : b ≤ b') (he : e' ≤ e)
    (hQ : e ≤ Q.length) (h : ∃ r, MatchAt (Q.extract b e) R r) :
    ∃ r, MatchAt (Q.extract b' e') R r := by
  obtain ⟨r, hr⟩ := h
  rw [matchAt_extract_iff hQ] at hr
  rcases Nat.lt_or_ge b' e' with hlt | hge
  · refine ⟨r + (b' - b), (matchAt_extract_iff (he.trans hQ)).mpr ⟨by omega, fun k hk => ?_⟩⟩
    have := hr.2 (b' - b + k) (by omega)
    rw [show r + (b' - b) + k = r + (b' - b + k) by omega, this,
      show b + (b' - b + k) = b' + k by omega]
  · exact ⟨0, (matchAt_extract_iff (he.trans hQ)).mpr ⟨by omega, fun k hk => by omega⟩⟩

end Windows

/-! ### Seeds -/

/-- **Membership in the set of all seeds.** A triple belongs to `seeds Q R` exactly when it is a
seed of `Q` and `R`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
theorem mem_seeds_iff [DecidableEq α] (Q R : List α) (s : Seed) :
    s ∈ seeds Q R ↔ IsSeed Q R s := by
  constructor
  · intro h
    simp only [seeds, Finset.mem_image, Finset.mem_filter] at h
    obtain ⟨x, ⟨-, hx⟩, rfl⟩ := h
    exact hx
  · intro h
    obtain ⟨hl, hq, hm⟩ := h
    have hr := ((matchAt_extract_iff hq).mp hm).1
    rw [Nat.add_sub_cancel_left] at hr
    simp only [seeds, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨(s.q, s.r, s.l), ⟨⟨?_, ?_, ?_⟩, hl, hq, hm⟩, rfl⟩ <;> dsimp only <;> omega

/-- **Full coverage needs the query characters in the reference.** If a finite set `S` whose
elements are all seeds of `Q` and `R` is fully covering for `Q`, then every character of `Q` occurs
in `R`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding".
https://doi.org/10.1038/s41467-019-09977-2 -/
theorem mem_of_isFullyCovering {Q R : List α} {S : Finset Seed} (hS : ∀ s ∈ S, IsSeed Q R s)
    (hcov : IsFullyCovering Q S) {c : α} (hc : c ∈ Q) : c ∈ R := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨s, hsS, hq, hil⟩ := hcov i hi
  obtain ⟨-, hQ, hm⟩ := hS s hsS
  have := ((matchAt_extract_iff hQ).mp hm).2 (i - s.q) (by omega)
  rw [show s.q + (i - s.q) = i by omega, List.getElem?_eq_getElem hi] at this
  exact List.mem_of_getElem? this

/-! ### The index operations -/

section Index

variable [DecidableEq α] {R : List α}

private theorem mem_extendBackward_iff {c : α} {s : List α} {O : List ℕ}
    (hO : ∀ r, r ∈ O ↔ MatchAt s R r) (r : ℕ) :
    r ∈ extendBackward R c O ↔ MatchAt (c :: s) R r := by
  simp only [extendBackward, List.mem_map, List.mem_filter, decide_eq_true_eq]
  rw [matchAt_cons_iff]
  constructor
  · rintro ⟨r', ⟨hr', hpos, hc⟩, rfl⟩
    rw [show r' - 1 + 1 = r' by omega]
    exact ⟨hc, (hO r').mp hr'⟩
  · rintro ⟨hc, hm⟩
    exact ⟨r + 1, ⟨(hO _).mpr hm, by omega, by simpa using hc⟩, by omega⟩

private theorem mem_extendForward_iff {c : α} {s : List α} {O : List ℕ}
    (hO : ∀ r, r ∈ O ↔ MatchAt s R r) (r : ℕ) :
    r ∈ extendForward R c s.length O ↔ MatchAt (s ++ [c]) R r := by
  simp only [extendForward, List.mem_filter, decide_eq_true_eq, matchAt_append_singleton_iff, hO]

/-- **Backward extension prepends a character.** For every pattern `s` and character `c`, an offset
belongs to `extendBackward R c (occurrences s R)` exactly when it is an occurrence of `c :: s` in
`R`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (the index functions
and their extensions). https://doi.org/10.1038/s41467-019-09977-2 -/
theorem mem_extendBackward_occurrences (R : List α) (c : α) (s : List α) (r : ℕ) :
    r ∈ extendBackward R c (occurrences s R) ↔ r ∈ occurrences (c :: s) R := by
  rw [mem_occurrences_iff]
  exact mem_extendBackward_iff (fun r => mem_occurrences_iff s R r) r

/-- **Forward extension appends a character.** For every pattern `s` and character `c`, an offset
belongs to `extendForward R c s.length (occurrences s R)` exactly when it is an occurrence of
`s ++ [c]` in `R`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (the index functions
and their extensions). https://doi.org/10.1038/s41467-019-09977-2 -/
theorem mem_extendForward_occurrences (R : List α) (c : α) (s : List α) (r : ℕ) :
    r ∈ extendForward R c s.length (occurrences s R) ↔ r ∈ occurrences (s ++ [c]) R := by
  rw [mem_occurrences_iff]
  exact mem_extendForward_iff (fun r => mem_occurrences_iff s R r) r

end Index

/-! ### Maximal extensions -/

section Extensions

variable [DecidableEq α]

private theorem maxBackward_nil (Q R : List α) : ∀ b : ℕ, maxBackward Q R b [] = (b, [])
  | 0 => rfl
  | b + 1 => by
    simp only [maxBackward]
    split
    · simp [extendBackward]
    · rfl

private theorem extendForwardWhile_nil (R : List α) (b : ℕ) :
    ∀ (cs : List α) (e : ℕ), extendForwardWhile R b cs e [] = (e, [])
  | [], _ => rfl
  | c :: cs, e => by
    simp [extendForwardWhile, extendForward]

private theorem maxBackward_spec (Q R : List α) (e : ℕ) (he : e ≤ Q.length) :
    ∀ (b : ℕ) (O : List ℕ), b ≤ e → (∀ r, r ∈ O ↔ MatchAt (Q.extract b e) R r) →
      (∀ r, r ∈ (maxBackward Q R b O).2 ↔
        MatchAt (Q.extract (maxBackward Q R b O).1 e) R r) ∧
      ((maxBackward Q R b O).2 = [] ↔ O = []) ∧
      ((maxBackward Q R b O).1 = 0 ∨
        ∀ r, ¬ MatchAt (Q.extract ((maxBackward Q R b O).1 - 1) e) R r)
  | 0, O, _, hO => ⟨hO, Iff.rfl, Or.inl rfl⟩
  | b + 1, O, hbe, hO => by
    have hb : b < Q.length := by omega
    have hO' : ∀ r, r ∈ extendBackward R Q[b] O ↔ MatchAt (Q.extract b e) R r := by
      rw [extract_eq_cons (by omega) hb]
      exact mem_extendBackward_iff hO
    simp only [maxBackward, List.getElem?_eq_getElem hb]
    split
    · next hE =>
      refine ⟨hO, Iff.rfl, Or.inr fun r hr => ?_⟩
      rw [List.isEmpty_iff] at hE
      simpa [hE] using (hO' r).mpr (by simpa using hr)
    · next hE =>
      obtain ⟨h1, h2, h3⟩ := maxBackward_spec Q R e he b _ (by omega) hO'
      refine ⟨h1, ?_, h3⟩
      rw [h2]
      constructor
      · intro h
        exact absurd (List.isEmpty_iff.mpr h) hE
      · rintro rfl
        exact absurd (by simp [extendBackward]) hE

private theorem extendForwardWhile_spec (Q R : List α) (b : ℕ) :
    ∀ (cs : List α) (e : ℕ) (O : List ℕ), cs = Q.drop e → b ≤ e → e ≤ Q.length →
      (∀ r, r ∈ O ↔ MatchAt (Q.extract b e) R r) →
      e ≤ (extendForwardWhile R b cs e O).1 ∧ (extendForwardWhile R b cs e O).1 ≤ Q.length ∧
      (∀ r, r ∈ (extendForwardWhile R b cs e O).2 ↔
        MatchAt (Q.extract b (extendForwardWhile R b cs e O).1) R r) ∧
      ((extendForwardWhile R b cs e O).2 = [] ↔ O = []) ∧
      ((extendForwardWhile R b cs e O).1 = Q.length ∨
        ∀ r, ¬ MatchAt (Q.extract b ((extendForwardWhile R b cs e O).1 + 1)) R r)
  | [], e, O, hcs, _, he, hO => by
    have : Q.length ≤ e := by
      have := congrArg List.length hcs
      simp only [List.length_nil, List.length_drop] at this
      omega
    exact ⟨le_rfl, he, hO, Iff.rfl, Or.inl (by simp only [extendForwardWhile]; omega)⟩
  | c :: cs, e, O, hcs, hbe, he, hO => by
    have hlt : e < Q.length := by
      have := congrArg List.length hcs
      simp only [List.length_cons, List.length_drop] at this
      omega
    rw [List.drop_eq_getElem_cons hlt] at hcs
    obtain ⟨rfl, rfl⟩ := List.cons.inj hcs
    have hlen : (Q.extract b e).length = e - b := length_extract_of_le he
    have hO' : ∀ r, r ∈ extendForward R Q[e] (e - b) O ↔
        MatchAt (Q.extract b (e + 1)) R r := by
      rw [extract_succ_eq_append hbe hlt, ← hlen]
      exact mem_extendForward_iff hO
    simp only [extendForwardWhile]
    split
    · next hE =>
      refine ⟨le_rfl, he, hO, Iff.rfl, Or.inr fun r hr => ?_⟩
      rw [List.isEmpty_iff] at hE
      simpa [hE] using (hO' r).mpr hr
    · next hE =>
      obtain ⟨h0, h1, h2, h3, h4⟩ :=
        extendForwardWhile_spec Q R b _ (e + 1) _ rfl (by omega) hlt hO'
      refine ⟨by omega, h1, h2, ?_, h4⟩
      rw [h3]
      constructor
      · intro h
        exact absurd (List.isEmpty_iff.mpr h) hE
      · rintro rfl
        exact absurd (by simp [extendForward]) hE

private theorem startOccurrences_spec {Q R : List α} {i : ℕ} (hi : i < Q.length) (r : ℕ) :
    r ∈ startOccurrences Q R i ↔ MatchAt (Q.extract i (i + 1)) R r := by
  simp only [startOccurrences, List.getElem?_eq_getElem hi, extract_self_succ hi]
  exact mem_occurrences_iff _ _ _

private theorem startOccurrences_of_le {Q R : List α} {i : ℕ} (hi : Q.length ≤ i) :
    startOccurrences Q R i = [] := by
  simp [startOccurrences, List.getElem?_eq_none hi]

private theorem backwardForward_spec {Q R : List α} {i : ℕ} (hi : i < Q.length) :
    (backwardForward Q R i).1 ≤ i ∧ i + 1 ≤ (backwardForward Q R i).2.1 ∧
    (backwardForward Q R i).2.1 ≤ Q.length ∧
    (∀ r, r ∈ (backwardForward Q R i).2.2 ↔
      MatchAt (Q.extract (backwardForward Q R i).1 (backwardForward Q R i).2.1) R r) ∧
    ((backwardForward Q R i).2.2 = [] ↔ startOccurrences Q R i = []) ∧
    ((backwardForward Q R i).1 = 0 ∨
      ∀ r, ¬ MatchAt (Q.extract ((backwardForward Q R i).1 - 1) (i + 1)) R r) ∧
    ((backwardForward Q R i).2.1 = Q.length ∨
      ∀ r, ¬ MatchAt (Q.extract (backwardForward Q R i).1 ((backwardForward Q R i).2.1 + 1))
        R r) := by
  have hb := maxBackward_fst_le Q R i (startOccurrences Q R i)
  obtain ⟨hB1, hB2, hB3⟩ :=
    maxBackward_spec Q R (i + 1) (by omega) i _ (by omega) (startOccurrences_spec hi)
  obtain ⟨hF0, hF1, hF2, hF3, hF4⟩ :=
    extendForwardWhile_spec Q R (maxBackward Q R i (startOccurrences Q R i)).1
      (Q.drop (i + 1)) (i + 1) _ rfl (by omega) (by omega) hB1
  simp only [backwardForward, maxForward]
  exact ⟨hb, hF0, hF1, hF2, hF3.trans hB2, hB3, hF4⟩

private theorem forwardBackward_spec {Q R : List α} {i : ℕ} (hi : i < Q.length) :
    (forwardBackward Q R i).1 ≤ i ∧ i + 1 ≤ (forwardBackward Q R i).2.1 ∧
    (forwardBackward Q R i).2.1 ≤ Q.length ∧
    (∀ r, r ∈ (forwardBackward Q R i).2.2 ↔
      MatchAt (Q.extract (forwardBackward Q R i).1 (forwardBackward Q R i).2.1) R r) ∧
    ((forwardBackward Q R i).2.2 = [] ↔ startOccurrences Q R i = []) ∧
    ((forwardBackward Q R i).1 = 0 ∨
      ∀ r, ¬ MatchAt (Q.extract ((forwardBackward Q R i).1 - 1) (forwardBackward Q R i).2.1)
        R r) ∧
    ((forwardBackward Q R i).2.1 = Q.length ∨
      ∀ r, ¬ MatchAt (Q.extract i ((forwardBackward Q R i).2.1 + 1)) R r) := by
  obtain ⟨hF0, hF1, hF2, hF3, hF4⟩ :=
    extendForwardWhile_spec Q R i (Q.drop (i + 1)) (i + 1) _ rfl (by omega) (by omega)
      (startOccurrences_spec hi)
  have hb := maxBackward_fst_le Q R i
    (extendForwardWhile R i (Q.drop (i + 1)) (i + 1) (startOccurrences Q R i)).2
  obtain ⟨hB1, hB2, hB3⟩ :=
    maxBackward_spec Q R _ hF1 i _ (by omega) hF2
  simp only [forwardBackward, maxForward]
  exact ⟨hb, hF0, hF1, hB1, hB2.trans hF3, hB3, hF4⟩

end Extensions

/-! ### Maximally spanning seeds -/

section MaximallySpanningResults

variable [DecidableEq α]

private theorem mem_seedsOf_iff {b e : ℕ} {O : List ℕ} {s : Seed} :
    s ∈ seedsOf b e O ↔ s.q = b ∧ s.l = e - b ∧ s.r ∈ O := by
  simp only [seedsOf, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨rfl, rfl, hr⟩
  · obtain ⟨q, r, l⟩ := s
    rintro ⟨hq, hl, hr⟩
    simp only at hq hl hr
    subst hq hl
    exact ⟨r, hr, rfl⟩

private theorem seedsBegin_le {S : Finset Seed} {s : Seed} (h : s ∈ S) : seedsBegin S ≤ s.q := by
  rw [seedsBegin, dite_eq_left ⟨s, h⟩]
  exact Finset.inf'_le _ h

private theorem exists_seedsBegin_eq {S : Finset Seed} (h : S.Nonempty) :
    ∃ s ∈ S, seedsBegin S = s.q := by
  rw [seedsBegin, dite_eq_left h]
  exact Finset.exists_mem_eq_inf' h _

private theorem le_seedsEnd {S : Finset Seed} {s : Seed} (h : s ∈ S) :
    s.q + s.l ≤ seedsEnd S :=
  Finset.le_sup (f := fun s : Seed => s.q + s.l) h

private theorem exists_seedsEnd_eq {S : Finset Seed} (h : S.Nonempty) :
    ∃ s ∈ S, seedsEnd S = s.q + s.l :=
  Finset.exists_mem_eq_sup S h _

private theorem maximallySpanning_of_start_nil {Q R : List α} {i : ℕ}
    (h : startOccurrences Q R i = []) : maximallySpanning Q R i = ∅ := by
  simp [maximallySpanning, backwardForward, forwardBackward, maxForward, h, maxBackward_nil,
    extendForwardWhile_nil, seedsOf]

private theorem mem_maximallySpanning_iff {Q R : List α} {i : ℕ} {s : Seed} :
    s ∈ maximallySpanning Q R i ↔
      (s.q = (backwardForward Q R i).1 ∧
        s.l = (backwardForward Q R i).2.1 - (backwardForward Q R i).1 ∧
        s.r ∈ (backwardForward Q R i).2.2) ∨
      (s.q = (forwardBackward Q R i).1 ∧
        s.l = (forwardBackward Q R i).2.1 - (forwardBackward Q R i).1 ∧
        s.r ∈ (forwardBackward Q R i).2.2) := by
  rw [maximallySpanning, Finset.mem_union, mem_seedsOf_iff, mem_seedsOf_iff]

private theorem startOccurrences_ne_nil {Q R : List α} {i : ℕ} (hi : i < Q.length)
    (h : ∃ r, MatchAt (Q.extract i (i + 1)) R r) : startOccurrences Q R i ≠ [] := by
  obtain ⟨r, hr⟩ := h
  intro h0
  have := (startOccurrences_spec hi r).mpr hr
  rw [h0] at this
  simp at this

/-- **The procedure returns seeds covering the position.** Every element of
`maximallySpanning Q R i` is a seed of `Q` and `R` that covers `i`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Maximally
spanning seeds") and Supplementary Note 3. https://doi.org/10.1038/s41467-019-09977-2 -/
theorem isSeed_of_mem_maximallySpanning {Q R : List α} {i : ℕ} {s : Seed}
    (hs : s ∈ maximallySpanning Q R i) : IsSeed Q R s ∧ s.Covers i := by
  rcases Nat.lt_or_ge i Q.length with hi | hi
  · obtain ⟨hb1, he1, hE1, hR1, -, -, -⟩ := backwardForward_spec (R := R) hi
    obtain ⟨hb2, he2, hE2, hR2, -, -, -⟩ := forwardBackward_spec (R := R) hi
    rcases mem_maximallySpanning_iff.mp hs with ⟨hq, hl, hr⟩ | ⟨hq, hl, hr⟩
    · refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
      rw [hq, hl, Nat.add_sub_cancel' (by omega)]
      exact (hR1 _).mp hr
    · refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
      rw [hq, hl, Nat.add_sub_cancel' (by omega)]
      exact (hR2 _).mp hr
  · rw [maximallySpanning_of_start_nil (startOccurrences_of_le hi)] at hs
    simp at hs

/-- **When the procedure returns seeds.** The output of the procedure at the query position `i` is
nonempty exactly when `i < |Q|` and the character `Q[i]` occurs in `R`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Maximally
spanning seeds") and Supplementary Note 3. https://doi.org/10.1038/s41467-019-09977-2 -/
theorem maximallySpanning_nonempty_iff {Q R : List α} {i : ℕ} :
    (maximallySpanning Q R i).Nonempty ↔ ∃ h : i < Q.length, Q[i] ∈ R := by
  constructor
  · intro hne
    have hi : i < Q.length := by
      by_contra hi
      rw [maximallySpanning_of_start_nil (startOccurrences_of_le (by omega))] at hne
      simp at hne
    refine ⟨hi, ?_⟩
    have hstart : startOccurrences Q R i ≠ [] := by
      intro h
      rw [maximallySpanning_of_start_nil h] at hne
      simp at hne
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hstart
    rw [startOccurrences_spec hi, extract_self_succ hi] at hr
    exact (List.singleton_infix_iff _ _).mp (exists_matchAt_iff_isInfix _ _ |>.mp ⟨r, hr⟩)
  · rintro ⟨hi, hm⟩
    obtain ⟨-, -, -, -, hN1, -, -⟩ := backwardForward_spec (R := R) hi
    have hstart : startOccurrences Q R i ≠ [] := by
      refine startOccurrences_ne_nil hi ?_
      rw [extract_self_succ hi]
      exact (exists_matchAt_iff_isInfix _ _).mpr ((List.singleton_infix_iff _ _).mpr hm)
    obtain ⟨r1, hr1⟩ := List.exists_mem_of_ne_nil _ (fun h => hstart (hN1.mp h))
    exact ⟨_, (mem_maximallySpanning_iff (s := ⟨_, r1, _⟩)).mpr (Or.inl ⟨rfl, rfl, hr1⟩)⟩

/-- **Corollary 1: the procedure is maximally spanning.** For every query `Q`, reference `R` and
position `i`, the output `S = maximallySpanning Q R i` is maximally spanning for `i`: every element
of `S` covers `i`, and no seed of `Q` and `R` covering `i` starts before `S.begin` or ends after
`S.end`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", Corollary 1 and its
proof. https://doi.org/10.1038/s41467-019-09977-2 -/
theorem isMaximallySpanning_maximallySpanning (Q R : List α) (i : ℕ) :
    IsMaximallySpanning Q R i (maximallySpanning Q R i) := by
  refine ⟨fun s hs => (isSeed_of_mem_maximallySpanning hs).2, fun s' hs' hc => ?_⟩
  obtain ⟨hl', hQ', hm'⟩ := (mem_seeds_iff Q R s').mp hs'
  obtain ⟨hq'i, hil'⟩ := hc
  have hi : i < Q.length := by omega
  have hocc : ∃ r, MatchAt (Q.extract s'.q (s'.q + s'.l)) R r := ⟨_, hm'⟩
  obtain ⟨hb1, he1, hE1, hR1, hN1, hB1, hF1⟩ := backwardForward_spec (R := R) hi
  obtain ⟨hb2, he2, hE2, hR2, hN2, hB2, hF2⟩ := forwardBackward_spec (R := R) hi
  have hstart : startOccurrences Q R i ≠ [] :=
    startOccurrences_ne_nil hi (exists_matchAt_extract_mono hq'i (by omega) hQ' hocc)
  obtain ⟨r1, hr1⟩ := List.exists_mem_of_ne_nil _ (fun h => hstart (hN1.mp h))
  obtain ⟨r2, hr2⟩ := List.exists_mem_of_ne_nil _ (fun h => hstart (hN2.mp h))
  have h1 : seedsBegin (maximallySpanning Q R i) ≤ (backwardForward Q R i).1 :=
    seedsBegin_le ((mem_maximallySpanning_iff (s := ⟨_, r1, _⟩)).mpr (Or.inl ⟨rfl, rfl, hr1⟩))
  have h2 : (forwardBackward Q R i).1 + ((forwardBackward Q R i).2.1 - (forwardBackward Q R i).1)
      ≤ seedsEnd (maximallySpanning Q R i) :=
    le_seedsEnd ((mem_maximallySpanning_iff (s := ⟨_, r2, _⟩)).mpr (Or.inr ⟨rfl, rfl, hr2⟩))
  constructor
  · refine h1.trans ?_
    rcases Nat.lt_or_ge s'.q (backwardForward Q R i).1 with hlt | hge
    · exfalso
      rcases hB1 with h0 | hno
      · omega
      · obtain ⟨r, hr⟩ := exists_matchAt_extract_mono
          (b' := (backwardForward Q R i).1 - 1) (e' := i + 1) (by omega) (by omega) hQ' hocc
        exact hno r hr
    · exact hge
  · refine le_trans ?_ h2
    rcases Nat.lt_or_ge (forwardBackward Q R i).2.1 (s'.q + s'.l) with hlt | hge
    · exfalso
      rcases hF2 with h0 | hno
      · omega
      · obtain ⟨r, hr⟩ := exists_matchAt_extract_mono
          (b' := i) (e' := (forwardBackward Q R i).2.1 + 1) hq'i (by omega) hQ' hocc
        exact hno r hr
    · omega

/-- **The span joins the two extension intervals.** The span at the position `i` is the least start
and the greatest end of the two query intervals that the procedure reaches: the backward-first start
is at most the forward-first start, and the backward-first end is at most the forward-first end.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", Corollary 1 and its
proof. https://doi.org/10.1038/s41467-019-09977-2 -/
theorem maximallySpanningSpan_eq_min_max (Q R : List α) (i : ℕ) :
    maximallySpanningSpan Q R i =
      (min (backwardForward Q R i).1 (forwardBackward Q R i).1,
        max (backwardForward Q R i).2.1 (forwardBackward Q R i).2.1) := by
  by_cases hstart : startOccurrences Q R i = []
  · simp [maximallySpanningSpan, backwardForward, forwardBackward, maxForward, hstart,
      maxBackward_nil, extendForwardWhile_nil]
  have hi : i < Q.length := by
    by_contra hi
    exact hstart (startOccurrences_of_le (by omega))
  obtain ⟨hb1, he1, hE1, hR1, hN1, hB1, hF1⟩ := backwardForward_spec (R := R) hi
  obtain ⟨hb2, he2, hE2, hR2, hN2, hB2, hF2⟩ := forwardBackward_spec (R := R) hi
  obtain ⟨r1, hr1⟩ := List.exists_mem_of_ne_nil _ (fun h => hstart (hN1.mp h))
  obtain ⟨r2, hr2⟩ := List.exists_mem_of_ne_nil _ (fun h => hstart (hN2.mp h))
  have hocc1 : ∃ r, MatchAt (Q.extract (backwardForward Q R i).1 (backwardForward Q R i).2.1) R r :=
    ⟨r1, (hR1 r1).mp hr1⟩
  have hocc2 : ∃ r, MatchAt (Q.extract (forwardBackward Q R i).1 (forwardBackward Q R i).2.1) R r :=
    ⟨r2, (hR2 r2).mp hr2⟩
  have hb : (backwardForward Q R i).1 ≤ (forwardBackward Q R i).1 := by
    rcases Nat.lt_or_ge (forwardBackward Q R i).1 (backwardForward Q R i).1 with hlt | hge
    · exfalso
      rcases hB1 with h0 | hno
      · omega
      · obtain ⟨r, hr⟩ := exists_matchAt_extract_mono
          (b' := (backwardForward Q R i).1 - 1) (e' := i + 1) (by omega) (by omega) hE2 hocc2
        exact hno r hr
    · exact hge
  have he : (backwardForward Q R i).2.1 ≤ (forwardBackward Q R i).2.1 := by
    rcases Nat.lt_or_ge (forwardBackward Q R i).2.1 (backwardForward Q R i).2.1 with hlt | hge
    · exfalso
      rcases hF2 with h0 | hno
      · omega
      · obtain ⟨r, hr⟩ := exists_matchAt_extract_mono
          (b' := i) (e' := (forwardBackward Q R i).2.1 + 1) (by omega) (by omega) hE1 hocc1
        exact hno r hr
    · exact hge
  simp only [maximallySpanningSpan, min_eq_left hb, max_eq_right he]

/-- **The output spans the two extension intervals.** If `S = maximallySpanning Q R i` is nonempty,
then `S.begin` and `S.end` are the two components of `maximallySpanningSpan Q R i`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", Corollary 2 and its
proof. https://doi.org/10.1038/s41467-019-09977-2 -/
theorem seedsBegin_seedsEnd_maximallySpanning {Q R : List α} {i : ℕ}
    (h : (maximallySpanning Q R i).Nonempty) :
    seedsBegin (maximallySpanning Q R i) = (maximallySpanningSpan Q R i).1 ∧
      seedsEnd (maximallySpanning Q R i) = (maximallySpanningSpan Q R i).2 := by
  obtain ⟨hi, hm⟩ := maximallySpanning_nonempty_iff.mp h
  obtain ⟨hb1, he1, hE1, hR1, hN1, -, -⟩ := backwardForward_spec (R := R) hi
  obtain ⟨hb2, he2, hE2, hR2, hN2, -, -⟩ := forwardBackward_spec (R := R) hi
  have hstart : startOccurrences Q R i ≠ [] := by
    refine startOccurrences_ne_nil hi ?_
    rw [extract_self_succ hi]
    exact (exists_matchAt_iff_isInfix _ _).mpr ((List.singleton_infix_iff _ _).mpr hm)
  obtain ⟨r1, hr1⟩ := List.exists_mem_of_ne_nil _ (fun h => hstart (hN1.mp h))
  obtain ⟨r2, hr2⟩ := List.exists_mem_of_ne_nil _ (fun h => hstart (hN2.mp h))
  have hs1 := (mem_maximallySpanning_iff (s := ⟨_, r1, _⟩)).mpr (Or.inl ⟨rfl, rfl, hr1⟩)
  have hs2 := (mem_maximallySpanning_iff (s := ⟨_, r2, _⟩)).mpr (Or.inr ⟨rfl, rfl, hr2⟩)
  have hb1' : seedsBegin (maximallySpanning Q R i) ≤ (backwardForward Q R i).1 := seedsBegin_le hs1
  have hb2' : seedsBegin (maximallySpanning Q R i) ≤ (forwardBackward Q R i).1 := seedsBegin_le hs2
  have he1' : (backwardForward Q R i).1 + ((backwardForward Q R i).2.1 - (backwardForward Q R i).1)
      ≤ seedsEnd (maximallySpanning Q R i) := le_seedsEnd hs1
  have he2' : (forwardBackward Q R i).1 + ((forwardBackward Q R i).2.1 - (forwardBackward Q R i).1)
      ≤ seedsEnd (maximallySpanning Q R i) := le_seedsEnd hs2
  obtain ⟨s, hs, hsb⟩ := exists_seedsBegin_eq h
  obtain ⟨t, ht, hte⟩ := exists_seedsEnd_eq h
  rw [maximallySpanningSpan_eq_min_max]
  constructor
  · rcases mem_maximallySpanning_iff.mp hs with ⟨hq, -, -⟩ | ⟨hq, -, -⟩ <;>
      · rw [min_def]
        split <;> omega
  · rcases mem_maximallySpanning_iff.mp ht with ⟨hq, hl, -⟩ | ⟨hq, hl, -⟩ <;>
      · rw [max_def]
        split <;> omega

/-- **Seeds enclosing an output seed share its query interval.** If `s` belongs to
`maximallySpanning Q R i` and a seed `s'` of `Q` and `R` satisfies `s'.q ≤ s.q` and
`s.q + s.l ≤ s'.q + s'.l`, then `s'.q = s.q` and `s'.l = s.l`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", the paragraph after
Corollary 1 (maximally spanning seeds and SMEMs). https://doi.org/10.1038/s41467-019-09977-2 -/
theorem eq_of_mem_maximallySpanning_of_le {Q R : List α} {i : ℕ} {s s' : Seed}
    (hs : s ∈ maximallySpanning Q R i) (hs' : s' ∈ seeds Q R) (hq : s'.q ≤ s.q)
    (hl : s.q + s.l ≤ s'.q + s'.l) : s'.q = s.q ∧ s'.l = s.l := by
  obtain ⟨-, hcq, hcl⟩ := isSeed_of_mem_maximallySpanning hs
  obtain ⟨hl', hQ', hm'⟩ := (mem_seeds_iff Q R s').mp hs'
  have hi : i < Q.length := by omega
  have hocc : ∃ r, MatchAt (Q.extract s'.q (s'.q + s'.l)) R r := ⟨_, hm'⟩
  obtain ⟨hb1, he1, hE1, hR1, hN1, hB1, hF1⟩ := backwardForward_spec (R := R) hi
  obtain ⟨hb2, he2, hE2, hR2, hN2, hB2, hF2⟩ := forwardBackward_spec (R := R) hi
  rcases mem_maximallySpanning_iff.mp hs with ⟨hsq, hsl, -⟩ | ⟨hsq, hsl, -⟩
  · have hq1 : (backwardForward Q R i).1 ≤ s'.q := by
      rcases Nat.lt_or_ge s'.q (backwardForward Q R i).1 with hlt | hge
      · exfalso
        rcases hB1 with h0 | hno
        · omega
        · obtain ⟨r, hr⟩ := exists_matchAt_extract_mono
            (b' := (backwardForward Q R i).1 - 1) (e' := i + 1) (by omega) (by omega) hQ' hocc
          exact hno r hr
      · exact hge
    have hl1 : s'.q + s'.l ≤ (backwardForward Q R i).2.1 := by
      rcases Nat.lt_or_ge (backwardForward Q R i).2.1 (s'.q + s'.l) with hlt | hge
      · exfalso
        rcases hF1 with h0 | hno
        · omega
        · obtain ⟨r, hr⟩ := exists_matchAt_extract_mono
            (b' := (backwardForward Q R i).1) (e' := (backwardForward Q R i).2.1 + 1)
            (by omega) (by omega) hQ' hocc
          exact hno r hr
      · exact hge
    omega
  · have hl2 : s'.q + s'.l ≤ (forwardBackward Q R i).2.1 := by
      rcases Nat.lt_or_ge (forwardBackward Q R i).2.1 (s'.q + s'.l) with hlt | hge
      · exfalso
        rcases hF2 with h0 | hno
        · omega
        · obtain ⟨r, hr⟩ := exists_matchAt_extract_mono
            (b' := i) (e' := (forwardBackward Q R i).2.1 + 1) (by omega) (by omega) hQ' hocc
          exact hno r hr
      · exact hge
    have hq2 : (forwardBackward Q R i).1 ≤ s'.q := by
      rcases Nat.lt_or_ge s'.q (forwardBackward Q R i).1 with hlt | hge
      · exfalso
        rcases hB2 with h0 | hno
        · omega
        · obtain ⟨r, hr⟩ := exists_matchAt_extract_mono
            (b' := (forwardBackward Q R i).1 - 1) (e' := (forwardBackward Q R i).2.1)
            (by omega) (by omega) hQ' hocc
          exact hno r hr
      · exact hge
    omega

/-- **Output seeds are non-enclosed among seeds over other intervals.** If `s` belongs to
`maximallySpanning Q R i` and `T` is a finite set of seeds of `Q` and `R` in which every element
with the query start and the length of `s` equals `s`, then `s` is non-enclosed in `T`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", the paragraph after
Corollary 1 (maximally spanning seeds and SMEMs). https://doi.org/10.1038/s41467-019-09977-2 -/
theorem isNonEnclosed_of_mem_maximallySpanning {Q R : List α} {i : ℕ} {s : Seed}
    {T : Finset Seed} (hs : s ∈ maximallySpanning Q R i) (hT : T ⊆ seeds Q R)
    (huniq : ∀ t ∈ T, t.q = s.q → t.l = s.l → t = s) : IsNonEnclosed T s := by
  rintro t ht hne ⟨hq, -, hl⟩
  obtain ⟨h1, h2⟩ := eq_of_mem_maximallySpanning_of_le hs (hT ht) hq hl
  exact hne (huniq t ht h1 h2)

end MaximallySpanningResults

/-! ### Binary seeding -/

section BinarySeedingResults

variable [DecidableEq α]

private theorem covers_mk {b e r j : ℕ} (hbj : b ≤ j) (hje : j < e) :
    Seed.Covers ⟨b, r, e - b⟩ j :=
  ⟨hbj, show j < b + (e - b) by omega⟩

private theorem binarySeeding_of_le {Q R : List α} {b e : ℕ} (h : e ≤ b) :
    binarySeeding Q R b e = ∅ := by
  rw [binarySeeding, dite_eq_right (by omega)]

private theorem binarySeeding_of_lt {Q R : List α} {b e : ℕ} (h : b < e) :
    binarySeeding Q R b e =
      maximallySpanning Q R ((b + e) / 2) ∪
        binarySeeding Q R b (maximallySpanningSpan Q R ((b + e) / 2)).1 ∪
        binarySeeding Q R (maximallySpanningSpan Q R ((b + e) / 2)).2 e := by
  rw [binarySeeding, dite_eq_left h]

private theorem isSeed_of_mem_binarySeeding_aux (Q R : List α) (s : Seed) (n : ℕ) :
    ∀ b e, e - b = n → s ∈ binarySeeding Q R b e → IsSeed Q R s := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b e hn hs
    rcases Nat.lt_or_ge b e with hlt | hge
    · rw [binarySeeding_of_lt hlt, Finset.mem_union, Finset.mem_union] at hs
      have h1 := maximallySpanningSpan_fst_le Q R ((b + e) / 2)
      have h2 := lt_maximallySpanningSpan_snd Q R ((b + e) / 2)
      rcases hs with (hs | hs) | hs
      · exact (isSeed_of_mem_maximallySpanning hs).1
      · exact ih _ (by omega) _ _ rfl hs
      · exact ih _ (by omega) _ _ rfl hs
    · rw [binarySeeding_of_le hge] at hs
      simp at hs

/-- **Binary seeding returns seeds.** Every element of `binarySeeding Q R b e` is a seed of `Q` and
`R`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Binary
seeding") and Supplementary Note 4. https://doi.org/10.1038/s41467-019-09977-2 -/
theorem isSeed_of_mem_binarySeeding {Q R : List α} {b e : ℕ} {s : Seed}
    (hs : s ∈ binarySeeding Q R b e) : IsSeed Q R s :=
  isSeed_of_mem_binarySeeding_aux Q R s _ b e rfl hs

private theorem covers_binarySeeding_aux (Q R : List α) (hQR : ∀ c ∈ Q, c ∈ R) (n : ℕ) :
    ∀ b e, e - b = n → e ≤ Q.length → ∀ j, b ≤ j → j < e →
      ∃ s ∈ binarySeeding Q R b e, s.Covers j := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b e hn he j hbj hje
    have hlt : b < e := by omega
    rw [binarySeeding_of_lt hlt]
    have hp1 : (b + e) / 2 < Q.length := by omega
    have h1 := maximallySpanningSpan_fst_le Q R ((b + e) / 2)
    have h2 := lt_maximallySpanningSpan_snd Q R ((b + e) / 2)
    rcases Nat.lt_or_ge j (maximallySpanningSpan Q R ((b + e) / 2)).1 with hj1 | hj1
    · obtain ⟨s, hs, hc⟩ := ih _ (by omega) b _ rfl (by omega) j hbj hj1
      exact ⟨s, Finset.mem_union_left _ (Finset.mem_union_right _ hs), hc⟩
    rcases Nat.lt_or_ge j (maximallySpanningSpan Q R ((b + e) / 2)).2 with hj2 | hj2
    · obtain ⟨hb1, he1, -, -, hN1, -, -⟩ := backwardForward_spec (R := R) hp1
      obtain ⟨hb2, he2, -, -, hN2, -, -⟩ := forwardBackward_spec (R := R) hp1
      have hstart : startOccurrences Q R ((b + e) / 2) ≠ [] := by
        refine startOccurrences_ne_nil hp1 ?_
        rw [extract_self_succ hp1]
        exact (exists_matchAt_iff_isInfix _ _).mpr
          ((List.singleton_infix_iff _ _).mpr (hQR _ (List.getElem_mem _)))
      obtain ⟨r1, hr1⟩ := List.exists_mem_of_ne_nil _ (fun h => hstart (hN1.mp h))
      obtain ⟨r2, hr2⟩ := List.exists_mem_of_ne_nil _ (fun h => hstart (hN2.mp h))
      rw [maximallySpanningSpan_eq_min_max] at hj1 hj2
      have hs1 := (mem_maximallySpanning_iff (s := ⟨_, r1, _⟩)).mpr (Or.inl ⟨rfl, rfl, hr1⟩)
      have hs2 := (mem_maximallySpanning_iff (s := ⟨_, r2, _⟩)).mpr (Or.inr ⟨rfl, rfl, hr2⟩)
      have hcases : ((backwardForward Q R ((b + e) / 2)).1 ≤ j ∧
          j < (backwardForward Q R ((b + e) / 2)).2.1) ∨
          ((forwardBackward Q R ((b + e) / 2)).1 ≤ j ∧
          j < (forwardBackward Q R ((b + e) / 2)).2.1) := by
        rcases min_le_iff.mp hj1 with h | h <;> rcases lt_max_iff.mp hj2 with h' | h' <;> omega
      rcases hcases with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact ⟨_, Finset.mem_union_left _ (Finset.mem_union_left _ hs1), covers_mk hl hr⟩
      · exact ⟨_, Finset.mem_union_left _ (Finset.mem_union_left _ hs2), covers_mk hl hr⟩
    · obtain ⟨s, hs, hc⟩ := ih _ (by omega) _ e rfl he j hj2 hje
      exact ⟨s, Finset.mem_union_right _ hs, hc⟩

/-- **Binary seeding is fully covering.** If every character of `Q` occurs in `R`, then binary
seeding on the whole query, `binarySeeding Q R 0 |Q|`, is fully covering for `Q`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Binary
seeding") and Supplementary Note 4. https://doi.org/10.1038/s41467-019-09977-2 -/
theorem isFullyCovering_binarySeeding {Q R : List α} (hQR : ∀ c ∈ Q, c ∈ R) :
    IsFullyCovering Q (binarySeeding Q R 0 Q.length) :=
  fun j hj => covers_binarySeeding_aux Q R hQR _ 0 Q.length rfl le_rfl j (Nat.zero_le j) hj

/-- **Recursive calls of binary seeding.** `BinarySeedingCall Q R J I` holds when binary seeding on
the interval `I = [b, e)`, with `b < e`, calls itself on the interval `J`: `J = [b, p₁)` or
`J = [p₂, e)`, where `(p₁, p₂)` is `maximallySpanningSpan Q R ⌊(b + e) / 2⌋`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", Corollary 2 and its
proof. https://doi.org/10.1038/s41467-019-09977-2 -/
def BinarySeedingCall (Q R : List α) (J I : ℕ × ℕ) : Prop :=
  I.1 < I.2 ∧ (J = (I.1, (maximallySpanningSpan Q R ((I.1 + I.2) / 2)).1) ∨
    J = ((maximallySpanningSpan Q R ((I.1 + I.2) / 2)).2, I.2))

/-- **Deciding recursive calls.** Over a type with decidable equality, whether binary seeding on one
interval calls itself on another is decidable.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", Corollary 2 and its
proof. https://doi.org/10.1038/s41467-019-09977-2 -/
instance decidableBinarySeedingCall (Q R : List α) (J I : ℕ × ℕ) :
    Decidable (BinarySeedingCall Q R J I) := by
  unfold BinarySeedingCall; infer_instance

/-- **The remainders are shorter.** For `b < e` and
`(p₁, p₂) = maximallySpanningSpan Q R ⌊(b + e) / 2⌋`, the remainders `[b, p₁)` and `[p₂, e)` have
total length `(p₁ - b) + (e - p₂)` less than `e - b`, with truncated subtraction, so that an empty
remainder has length `0`.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", Corollary 2 and its
proof. https://doi.org/10.1038/s41467-019-09977-2 -/
theorem binarySeeding_remainders_lt (Q R : List α) {b e : ℕ} (h : b < e) :
    (maximallySpanningSpan Q R ((b + e) / 2)).1 - b +
      (e - (maximallySpanningSpan Q R ((b + e) / 2)).2) < e - b := by
  have h1 := maximallySpanningSpan_fst_le Q R ((b + e) / 2)
  have h2 := lt_maximallySpanningSpan_snd Q R ((b + e) / 2)
  omega

/-- **Corollary 2: binary seeding terminates.** For every query `Q` and reference `R`, the relation
`BinarySeedingCall Q R` is well founded: there is no infinite sequence of intervals in which binary
seeding on each interval calls itself on the next.

Source: M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based
seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", Corollary 2 and its
proof. https://doi.org/10.1038/s41467-019-09977-2 -/
theorem wellFounded_binarySeedingCall (Q R : List α) : WellFounded (BinarySeedingCall Q R) := by
  refine Subrelation.wf (r := InvImage (· < ·) fun I : ℕ × ℕ => I.2 - I.1) (fun {J I} h => ?_)
    (InvImage.wf _ Nat.lt_wfRel.wf)
  obtain ⟨hlt, rfl | rfl⟩ := h
  · have := maximallySpanningSpan_fst_le Q R ((I.1 + I.2) / 2)
    simp only [InvImage]
    omega
  · have := lt_maximallySpanningSpan_snd Q R ((I.1 + I.2) / 2)
    simp only [InvImage]
    omega

end BinarySeedingResults

end

end Domains.Biology.ComputationalBiology.MaximallySpanningSeeds
