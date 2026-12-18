/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.StringOverlap
public import Mathlib.Data.List.Infix
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Greedy shortest common superstring: definitions

The definitions that the statements of `mgreedy_le_four_opt` and `tgreedy_le_three_opt` use (they
are proved in `CSLibExt.Biology.ComputationalBiology.ShortestSuperstringMGreedy` and
`CSLibExt.Biology.ComputationalBiology.ShortestSuperstringTGreedy`), moved here unchanged and under
their full names from `WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted`, so
that proofs can import them. The statement left in that module, `greedy_le_four_opt`, uses them
too. Following Blum, Jiang, Li, Tromp and Yannakakis (1994): the proper overlap `overlap` and the
merge `mergeStr` of two strings, common superstrings (`IsSuperstring`), substring-free lists of
strings (`SubstringFree`), the length `optLength` of a shortest common superstring, the list with
two positions removed (`eraseTwo`), and the runs of GREEDY (`GreedyReaches`) and of MGREEDY
(`MGreedyReaches`).

## References

* [A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, *Linear approximation of shortest
  superstrings* (Sections 1, 2 and 3)][blum1994linear]
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted

variable {α : Type*} [DecidableEq α]

/-- **Overlap.** `ov(s, t)` is the largest `k` with `k < |s|`, `k < |t|` and the last `k` letters of
`s` equal to the first `k` letters of `t` (so `s = u v`, `t = v w` with `|v| = k` and `u`, `w`
nonempty): `Cslib.Bioinformatics.Assembly.StringOverlap.overlapAux` searching the lengths
below `min (|s|, |t|)`, and `0` when there is none. Unlike that module's `overlap`, which allows
`k = min (|s|, |t|)`, it is a proper overlap, as in the source; MGREEDY's self-overlap `ov(s, s)`
needs this. -/
def overlap (s t : List α) : ℕ :=
  Cslib.Bioinformatics.Assembly.StringOverlap.overlapAux s t (min s.length t.length - 1)

/-- **Merge.** The merge of `s` and `t` is `pref(s, t) t`, where `pref(s, t)` is `s` without its
last `ov(s, t)` letters; `Cslib.Bioinformatics.Assembly.StringOverlap.merge` splices along that
module's non-proper overlap instead. -/
def mergeStr (s t : List α) : List α :=
  s.take (s.length - overlap s t) ++ t

/-- `x` is a **common superstring** of `S`: every string of `S` is a contiguous substring of
`x`. -/
def IsSuperstring (x : List α) (S : List (List α)) : Prop :=
  ∀ s ∈ S, s <:+: x

/-- `S` is **substring-free**: no string of `S` is a substring of a different string of `S`. -/
def SubstringFree (S : List (List α)) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, s <:+: t → s = t

/-- `OPT(S)`: the length of a shortest common superstring of `S`. -/
noncomputable def optLength (S : List (List α)) : ℕ :=
  sInf {n | ∃ x, IsSuperstring x S ∧ x.length = n}

/-- The list `L` with the entries at positions `i` and `j` removed. -/
def eraseTwo (L : List (List α)) (i j : Fin L.length) : List (List α) :=
  ((List.finRange L.length).filter (fun k => k ≠ i ∧ k ≠ j)).map fun k => L.get k

/-- `GreedyReaches L r`: some run of **GREEDY** on the list `L` ends with the single string `r`.
At each step a pair of distinct positions `i ≠ j` with maximum overlap among all such pairs is
merged, ties broken arbitrarily. -/
inductive GreedyReaches : List (List α) → List α → Prop
  | single (s : List α) : GreedyReaches [s] s
  | step (L : List (List α)) (i j : Fin L.length) (hij : i ≠ j)
      (hmax : ∀ i' j' : Fin L.length, i' ≠ j' →
        overlap (L.get i') (L.get j') ≤ overlap (L.get i) (L.get j))
      (r : List α) (h : GreedyReaches (mergeStr (L.get i) (L.get j) :: eraseTwo L i j) r) :
      GreedyReaches L r

/-- `MGreedyReaches L T R`: some run of **MGREEDY** started from the working list `L` and the
finished list `T` ends with the finished list `R`. At each step positions `i, j` (possibly equal)
of maximum overlap among all ordered pairs are chosen, ties broken arbitrarily; if `i ≠ j` the
two strings are replaced by their merge, and if `i = j` the string moves to the front of the
finished list. The source's `T` is a set; `mgreedy_le_four_opt` concatenates its strings in every
order. -/
inductive MGreedyReaches : List (List α) → List (List α) → List (List α) → Prop
  | done (T : List (List α)) : MGreedyReaches [] T T
  | mergeStep (L T : List (List α)) (i j : Fin L.length) (hij : i ≠ j)
      (hmax : ∀ i' j' : Fin L.length,
        overlap (L.get i') (L.get j') ≤ overlap (L.get i) (L.get j))
      (R : List (List α))
      (h : MGreedyReaches (mergeStr (L.get i) (L.get j) :: eraseTwo L i j) T R) :
      MGreedyReaches L T R
  | finish (L T : List (List α)) (i : Fin L.length)
      (hmax : ∀ i' j' : Fin L.length,
        overlap (L.get i') (L.get j') ≤ overlap (L.get i) (L.get i))
      (R : List (List α)) (h : MGreedyReaches (L.eraseIdx i) (L.get i :: T) R) :
      MGreedyReaches L T R

end WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted
