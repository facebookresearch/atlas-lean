/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CompactedDeBruijn
public meta import CSLibExt.Bioinformatics.Assembly.CompactedDeBruijn
public import Mathlib.Data.Char
public meta import Mathlib.Data.Char

/-!
# Tests for unitigs and the compacted de Bruijn graph

Executed fixtures: the `4`-mers of Figure 1 of Chikhi, Limasset and Medvedev (2016), whose unitigs
are `CCCT → CCTC → CTCT → TCTA` (spelling `CCCTCTA`) and the single `4`-mers `CCCC`, `CCCA`,
`CTAC`, `CTAA`; the compacted graph's edges there; an isolated cycle of four `3`-mers, a circular
unitig taken once, cut before its least `3`-mer, with an edge to itself; a single `3`-mer with a
self-loop; and walks read from walks of the compacted graph with offsets, one of them going round
the cycle. Closed checks: the theorem instantiated. Each run throws on a disagreement.
-/

namespace Cslib.Bioinformatics.Assembly.CompactedDeBruijn

open Cslib.Bioinformatics.Assembly.DeBruijn

/-- The `4`-mers of Figure 1 of Chikhi, Limasset and Medvedev (2016). -/
def K₁ : Finset (List Char) :=
  {"CCCC".toList, "CCCA".toList, "CCCT".toList, "CCTC".toList, "CTCT".toList, "TCTA".toList,
    "CTAC".toList, "CTAA".toList}

/-- The unitig `CCCT → CCTC → CTCT → TCTA` of `K₁`. -/
def U₁ : List (List Char) := ["CCCT".toList, "CCTC".toList, "CTCT".toList, "TCTA".toList]

-- `CCCC` has a self-loop, so its out-degree is `3`; `TCTA` branches into `CTAC` and `CTAA`.
#guard outDeg K₁ "CCCC".toList = 3 ∧ inDeg K₁ "CCCC".toList = 1
#guard outDeg K₁ "TCTA".toList = 2 ∧ inDeg K₁ "CCCT".toList = 1
#guard IsUnitig K₁ U₁ ∧ ¬IsCircular K₁ U₁
#guard spell U₁ = "CCCTCTA".toList ∧ kmers 4 (spell U₁) = U₁
-- A non-branching path that is not maximal, and a path through the branching `CCCC`.
#guard IsNonBranching K₁ (U₁.drop 1) ∧ ¬IsUnitig K₁ (U₁.drop 1)
#guard ¬IsNonBranching K₁ ("CCCC".toList :: U₁)
-- The vertices of the compacted graph.
#guard compactedVertices K₁ =
  {U₁, ["CCCC".toList], ["CCCA".toList], ["CTAC".toList], ["CTAA".toList]}
-- Its edges: `CCCC` to itself, to `CCCA` and to `U₁`; `U₁` to `CTAC` and `CTAA`; no other.
#guard compactedAdj K₁ ["CCCC".toList] ["CCCC".toList] ∧
  compactedAdj K₁ ["CCCC".toList] ["CCCA".toList] ∧ compactedAdj K₁ ["CCCC".toList] U₁ ∧
  compactedAdj K₁ U₁ ["CTAC".toList] ∧ compactedAdj K₁ U₁ ["CTAA".toList]
#guard ¬compactedAdj K₁ U₁ U₁ ∧ ¬compactedAdj K₁ ["CCCA".toList] U₁

-- The walk `CCCC → CCCT → CCTC` is read from `CCCC → U₁` with offsets `0` and `2`.
#guard IsWalk K₁ ["CCCC".toList, "CCCT".toList, "CCTC".toList]
#guard IsOffsetWalk K₁ [["CCCC".toList], U₁] 0 2 ∧
  reading [["CCCC".toList], U₁] 0 2 = ["CCCC".toList, "CCCT".toList, "CCTC".toList]
-- Offsets past the vertices are not valid.
#guard ¬IsOffsetWalk K₁ [U₁] 2 2 ∧ ¬IsOffsetWalk K₁ [["CCCC".toList], U₁] 1 0

/-- An isolated cycle `ACG → CGT → GTA → TAC → ACG` of `3`-mers of in- and out-degree `1`. -/
def K₂ : Finset (List Char) := {"ACG".toList, "CGT".toList, "GTA".toList, "TAC".toList}

/-- The circular unitig of `K₂`, cut before its least `3`-mer `ACG`. -/
def U₂ : List (List Char) := ["ACG".toList, "CGT".toList, "GTA".toList, "TAC".toList]

#guard IsUnitig K₂ U₂ ∧ IsCircular K₂ U₂
-- Its other rotations are unitigs too, but the compacted graph takes it once, with a self-loop.
#guard IsUnitig K₂ (U₂.rotate 2) ∧ compactedVertices K₂ = {U₂} ∧ compactedAdj K₂ U₂ U₂
-- Going once round the cycle: `GTA → TAC → ACG → CGT → GTA`, read from `U₂ → U₂`.
#guard IsOffsetWalk K₂ [U₂, U₂] 2 1 ∧
  reading [U₂, U₂] 2 1 = ["GTA".toList, "TAC".toList, "ACG".toList, "CGT".toList, "GTA".toList]
#guard spell (reading [U₂, U₂] 2 1) = "GTACGTA".toList

-- A single `3`-mer with a self-loop is a circular unitig of length `1`.
#guard compactedVertices {"AAA".toList} = {["AAA".toList]} ∧
  IsCircular {"AAA".toList} ["AAA".toList] ∧ compactedAdj {"AAA".toList} ["AAA".toList] ["AAA".toList]

-- The theorem, instantiated.
example : (compactedVertices K₁).card ≤ K₁.card :=
  (compactedDeBruijn_properties 4 (by decide) K₁ (by decide)).2.2.2.2.2.2.2.2.2.2.2.2.2

example (W : List (List Char)) (hW : IsWalk K₂ W) :
    ∃ Ps a b, IsOffsetWalk K₂ Ps a b ∧ reading Ps a b = W :=
  (compactedDeBruijn_properties 3 (by decide) K₂ (by decide)).2.2.2.2.2.2.2.2.1 W hW

example (v : List Char) (hv : v ∈ K₂) : ∃! P, P ∈ compactedVertices K₂ ∧ v ∈ P :=
  (compactedDeBruijn_properties 3 (by decide) K₂ (by decide)).2.2.1 v hv

end Cslib.Bioinformatics.Assembly.CompactedDeBruijn
