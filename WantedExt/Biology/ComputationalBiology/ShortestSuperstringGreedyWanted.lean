/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Greedy algorithms for the shortest common superstring

Blum, Jiang, Li, Tromp and Yannakakis (1994): for a finite set `S` of strings, assumed
substring-free (no string of `S` is a substring of another), a common superstring contains every
string of `S` as a contiguous substring, and `OPT(S)` is the length of a shortest one. The overlap
`ov(s, t)` is the largest `|v|` with `s = u v` and `t = v w` for nonempty `u, w`, and the merge of
`s` and `t` is `pref(s, t) t`, where `s = pref(s, t) v` (Section 2).

* GREEDY repeatedly merges a pair of distinct strings of maximum overlap, ties broken arbitrarily,
  until one string remains. Theorem 12: its output has length at most `4 OPT(S)`.
* MGREEDY repeatedly chooses `s, t` (not necessarily distinct) of maximum overlap, ties broken
  arbitrarily; if `s ≠ t` it replaces them by their merge, and if `s = t` it moves `s` to a set
  `T`; when no string is left it outputs the concatenation of the strings of `T`, in any order.
  Section 3 (its opening paragraph), from Theorems 8 and 10: its output has length at most
  `4 OPT(S)`.
* TGREEDY runs MGREEDY and then merges the strings of `T` by GREEDY. Theorem 11: its output has
  length at most `3 OPT(S)`.

This module states the bounds of GREEDY and TGREEDY (`greedy_le_four_opt`,
`tgreedy_le_three_opt`) and defines the runs of GREEDY (`GreedyReaches`). The bound of MGREEDY is
proved as `mgreedy_le_four_opt` in
`CSLibExt.Biology.ComputationalBiology.ShortestSuperstringMGreedy`, and the other definitions that
these statements use, the runs of MGREEDY (`MGreedyReaches`) included, are in
`CSLibExt.Biology.ComputationalBiology.ShortestSuperstringGreedyDefs`.

Every run with any tie-breaking is covered: the runs are relations (`GreedyReaches`,
`MGreedyReaches`), and the theorems hold for every result they relate to `S`, MGREEDY's for every
order of the strings of `T`. The strings of `S` are listed without repetition. Not recorded:
Theorem 18 (shortest superstring is MAX SNP-hard), which needs the class MAX SNP and L-reductions.
NP-completeness variants of the decision problem are in `WantedExt.Complexity.NPComplete`.

Sources: A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, "Linear approximation of shortest
superstrings", Journal of the ACM 41 (1994) 630–647, doi:10.1145/179812.179818, Sections 2 and 3
and Theorems 8, 10, 11 and 12.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Biology.ComputationalBiology.ShortestSuperstringGreedyDefs

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted

variable {α : Type*} [DecidableEq α]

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

/-- **GREEDY is a 4-approximation** (Blum, Jiang, Li, Tromp and Yannakakis 1994, Theorem 12):
for a nonempty, substring-free list `S` of strings without repetition, every result `r` of a run
of GREEDY on `S` is a common superstring of `S` of length at most `4 OPT(S)`.

Source: Blum, Jiang, Li, Tromp and Yannakakis (1994), Theorem 12. -/
public theorem_wanted greedy_le_four_opt (S : List (List α)) (hne : S ≠ []) (hnd : S.Nodup)
    (hfree : SubstringFree S) (r : List α) (hr : GreedyReaches S r) :
    IsSuperstring r S ∧ r.length ≤ 4 * optLength S

/-- **TGREEDY is a 3-approximation** (Blum, Jiang, Li, Tromp and Yannakakis 1994, Theorem 11): for
a nonempty, substring-free list `S` without repetition, for every run of MGREEDY from `S` with an
empty finished list that ends with the finished list `T`, and every result `r` of a run of GREEDY
on `T`, `r` is a common superstring of `S` of length at most `3 OPT(S)`.

Source: Blum, Jiang, Li, Tromp and Yannakakis (1994), Theorem 11. -/
public theorem_wanted tgreedy_le_three_opt (S : List (List α)) (hne : S ≠ []) (hnd : S.Nodup)
    (hfree : SubstringFree S) (T : List (List α)) (hT : MGreedyReaches S [] T) (r : List α)
    (hr : GreedyReaches T r) :
    IsSuperstring r S ∧ r.length ≤ 3 * optLength S

end WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted
