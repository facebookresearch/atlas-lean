/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.PanGenomeCompressedDeBruijn
public meta import Domains.Biology.ComputationalBiology.PanGenomeCompressedDeBruijn
public import Mathlib.Data.Char
public meta import Mathlib.Data.Char

/-!
# Tests for the compressed de Bruijn graph of a pan-genome

Executed fixtures:

* the string `ACTACGTACGTACG$` of Fig. 1 of Beller and Ohlebusch (2016) for `k = 3`: its seven
  `3`-mers, the edges between consecutive `3`-mers (and none between `TAC` and `ACT`, which overlap
  in `2` letters but never occur consecutively), predecessors and successors, the merged steps, the
  four nodes `ACTA`, `TACG`, `CGTA` and `CG$` of the compressed graph with their edges and their
  categories (unique or repeat node), and lists that are not compressed nodes;
* the strings `CACA` and `ACAC` without a sentinel for `k = 2`, where `CA` (the first `2`-mer of
  `CACA`) is left-maximal and `AC` (the last `2`-mer of `ACAC`) is right-maximal only through the
  virtual characters, so each has a single predecessor or successor; in `ACAC` the merged steps
  form a cycle, and in `AAA` the self-loop `AA → AA` is merged, so neither has a node there;
* the string `AAAA$` for `k = 2`, whose repeat node `[AA]` has an edge to itself.

Closed checks: the end sentinel of the first fixture, a string without one, and Lemma 1
instantiated on its nodes. Each run throws on a disagreement.
-/

set_option linter.hashCommand false
set_option linter.privateModule false

namespace DomainsTest.Biology.ComputationalBiology.PanGenomeCompressedDeBruijn

open Domains.Biology.ComputationalBiology.PanGenomeCompressedDeBruijn
open Cslib.Bioinformatics.Assembly.CompressedDeBruijnIndex

/-- A word over `Char`. -/
def w (s : String) : List Char := s.toList

/-- `S₁ = ACTACGTACGTACG$` of Fig. 1, with `$` as the end sentinel. -/
def S₁ : List Char := w "ACTACGTACGTACG$"

/-- The node `ACT → CTA` (label `ACTA`), the start node. -/
def N₁ : List (List Char) := [w "ACT", w "CTA"]
/-- The node `TAC → ACG` (label `TACG`). -/
def N₂ : List (List Char) := [w "TAC", w "ACG"]
/-- The node `CGT → GTA` (label `CGTA`). -/
def N₃ : List (List Char) := [w "CGT", w "GTA"]
/-- The node `CG$`, the stop node. -/
def N₄ : List (List Char) := [w "CG$"]

-- The seven `3`-mers.
#guard nodes 3 S₁ = {w "ACT", w "CTA", w "TAC", w "ACG", w "CGT", w "GTA", w "CG$"}
-- Edges join consecutive `3`-mers only: `TAC` and `ACT` overlap in `AC` but have no edge.
#guard Adj 3 S₁ (w "TAC") (w "ACG") ∧ Adj 3 S₁ (w "ACT") (w "CTA") ∧ Adj 3 S₁ (w "GTA") (w "TAC")
#guard ¬Adj 3 S₁ (w "TAC") (w "ACT") ∧ ¬Adj 3 S₁ (w "ACG") (w "TAC") ∧ ¬Adj 3 S₁ (w "CG$") (w "G$")
-- Predecessors and successors: `TAC` is entered from `CTA` and `GTA`, `ACG` left to `CGT` and
-- `CG$`; the first `3`-mer has no predecessor and the last one no successor.
#guard preds 3 S₁ (w "TAC") = {w "CTA", w "GTA"} ∧ preds 3 S₁ (w "ACG") = {w "TAC"}
#guard succs 3 S₁ (w "ACG") = {w "CGT", w "CG$"} ∧ succs 3 S₁ (w "TAC") = {w "ACG"}
#guard preds 3 S₁ (w "ACT") = ∅ ∧ succs 3 S₁ (w "CG$") = ∅
-- Lemma 1 on `3`-mers: `TAC` is the only left-maximal `3`-mer, `ACG` the only right-maximal one.
#guard IsLeftMaximal S₁ (w "TAC") ∧ IsRightMaximal S₁ (w "ACG")
#guard ¬IsLeftMaximal S₁ (w "ACG") ∧ ¬IsRightMaximal S₁ (w "TAC")
-- Merged steps.
#guard Merges 3 S₁ (w "TAC") (w "ACG") ∧ Merges 3 S₁ (w "ACT") (w "CTA") ∧
  Merges 3 S₁ (w "CGT") (w "GTA")
#guard ¬Merges 3 S₁ (w "CTA") (w "TAC") ∧ ¬Merges 3 S₁ (w "ACG") (w "CGT") ∧
  ¬Merges 3 S₁ (w "GTA") (w "TAC")
-- The four nodes of the compressed graph (Fig. 1) and their labels.
#guard IsCompressedNode 3 S₁ N₁ ∧ IsCompressedNode 3 S₁ N₂ ∧ IsCompressedNode 3 S₁ N₃ ∧
  IsCompressedNode 3 S₁ N₄
#guard label N₁ = w "ACTA" ∧ label N₂ = w "TACG" ∧ label N₃ = w "CGTA" ∧ label N₄ = w "CG$"
-- Lists that are not nodes: an unmerged prefix or suffix of a chain, a list with an unmerged
-- step, the empty list, and a word that does not occur.
#guard ¬IsCompressedNode 3 S₁ [w "TAC"] ∧ ¬IsCompressedNode 3 S₁ [w "ACG"] ∧
  ¬IsCompressedNode 3 S₁ [w "CTA", w "TAC", w "ACG"] ∧ ¬IsCompressedNode 3 S₁ [w "ACT", w "ACG"]
#guard ¬IsCompressedNode 3 S₁ [] ∧ ¬IsCompressedNode 3 S₁ [w "AAA"]
-- A chain of edges whose last step `ACG → CG$` is not merged (`ACG` has two successors).
#guard ¬IsCompressedNode 3 S₁ [w "TAC", w "ACG", w "CG$"]
-- The edges of the compressed graph: `ACTA → TACG`, `CGTA → TACG`, `TACG → CGTA`, `TACG → CG$`.
#guard CompressedAdj 3 S₁ N₁ N₂ ∧ CompressedAdj 3 S₁ N₃ N₂ ∧ CompressedAdj 3 S₁ N₂ N₃ ∧
  CompressedAdj 3 S₁ N₂ N₄
#guard ¬CompressedAdj 3 S₁ N₂ N₁ ∧ ¬CompressedAdj 3 S₁ N₄ N₂ ∧ ¬CompressedAdj 3 S₁ N₁ N₃
-- The steps inside a node are no edges of the compressed graph: no node has a self-loop here.
#guard ¬CompressedAdj 3 S₁ N₁ N₁ ∧ ¬CompressedAdj 3 S₁ N₂ N₂ ∧ ¬CompressedAdj 3 S₁ N₃ N₃
-- `ACTA` and `CG$` occur once, `TACG` three times and `CGTA` twice; `AAA` does not occur.
#guard IsUniqueNode S₁ N₁ ∧ IsUniqueNode S₁ N₄ ∧ IsRepeatNode S₁ N₂ ∧ IsRepeatNode S₁ N₃
#guard ¬IsRepeatNode S₁ N₁ ∧ ¬IsUniqueNode S₁ N₃ ∧ ¬IsUniqueNode S₁ [w "AAA"]

-- Without a sentinel: `CA` starts `CACA` and is left-maximal only through the virtual start
-- character, `AC` ends `ACAC` and is right-maximal only through the virtual end character.
#guard IsLeftMaximal (w "CACA") (w "CA") ∧ (preds 2 (w "CACA") (w "CA")).card = 1
#guard IsRightMaximal (w "ACAC") (w "AC") ∧ (succs 2 (w "ACAC") (w "AC")).card = 1
-- In `ACAC` the merged steps `AC → CA → AC` form a cycle: no chain is maximal.
#guard Merges 2 (w "ACAC") (w "AC") (w "CA") ∧ Merges 2 (w "ACAC") (w "CA") (w "AC")
#guard ¬IsCompressedNode 2 (w "ACAC") [w "AC", w "CA"] ∧ ¬IsCompressedNode 2 (w "ACAC") [w "CA"]
-- In `AAA` the self-loop `AA → AA` is a merged step, so `[AA]` is not a node either.
#guard Merges 2 (w "AAA") (w "AA") (w "AA") ∧ ¬IsCompressedNode 2 (w "AAA") [w "AA"]
-- In `AAAA$` the step `AA → AA` is not merged (`AA` also precedes `A$`): `[AA]` is a repeat node
-- with an edge to itself and one to the stop node `[A$]`.
#guard IsCompressedNode 2 (w "AAAA$") [w "AA"] ∧ IsCompressedNode 2 (w "AAAA$") [w "A$"]
#guard CompressedAdj 2 (w "AAAA$") [w "AA"] [w "AA"] ∧ CompressedAdj 2 (w "AAAA$") [w "AA"] [w "A$"]
#guard IsRepeatNode (w "AAAA$") [w "AA"] ∧ ¬CompressedAdj 2 (w "AAAA$") [w "A$"] [w "AA"]

/-! ### Closed checks -/

/-- `S₁` ends with the unique sentinel `$`. -/
theorem hasEndSentinel_S₁ : HasEndSentinel S₁ := ⟨w "ACTACGTACGTACG", '$', rfl, by decide⟩

/-- `ACAC` does not end with a unique sentinel: its last letter `C` occurs before. -/
theorem not_hasEndSentinel : ¬HasEndSentinel (w "ACAC") := by
  rintro ⟨T, z, h, hz⟩
  have hT := congrArg List.dropLast h
  have hzC := congrArg List.getLast? h
  rw [List.dropLast_concat] at hT
  rw [List.getLast?_concat] at hzC
  rw [← hT, ← Option.some_inj.mp hzC] at hz
  exact hz (by decide)

-- Lemma 1 on the node `TACG`: two predecessors (`ACTA` and `CGTA`), since `TAC` is left-maximal,
-- and two successors (`CGTA` and `CG$`), since `ACG` is right-maximal.
example : ∃ Q₁ Q₂, IsCompressedNode 3 S₁ Q₁ ∧ IsCompressedNode 3 S₁ Q₂ ∧ Q₁ ≠ Q₂ ∧
    CompressedAdj 3 S₁ Q₁ N₂ ∧ CompressedAdj 3 S₁ Q₂ N₂ :=
  (exists_two_preds_iff (by decide) (by decide) (by decide)).mpr (by decide)

example : ∃ Q₁ Q₂, IsCompressedNode 3 S₁ Q₁ ∧ IsCompressedNode 3 S₁ Q₂ ∧ Q₁ ≠ Q₂ ∧
    CompressedAdj 3 S₁ N₂ Q₁ ∧ CompressedAdj 3 S₁ N₂ Q₂ :=
  (exists_two_succs_iff_of_hasEndSentinel (by decide) hasEndSentinel_S₁ (by decide)).mpr
    (by decide)

-- The stop node `CG$` has no two successors: `CG$` is not right-maximal.
example : ¬∃ Q₁ Q₂, IsCompressedNode 3 S₁ Q₁ ∧ IsCompressedNode 3 S₁ Q₂ ∧ Q₁ ≠ Q₂ ∧
    CompressedAdj 3 S₁ N₄ Q₁ ∧ CompressedAdj 3 S₁ N₄ Q₂ := by
  rw [exists_two_succs_iff_of_hasEndSentinel (by decide) hasEndSentinel_S₁ (by decide)]
  decide

-- The labels occur in `S₁`.
example : label N₃ <:+: S₁ := label_isInfix (k := 3) (by decide) hasEndSentinel_S₁ (by decide)

end DomainsTest.Biology.ComputationalBiology.PanGenomeCompressedDeBruijn
