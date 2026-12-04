/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.GraftedReadsXBWT
import Mathlib.Tactic.NormNum

/-!
# Tests for XBWT runs of reads grafted onto an assembled genome

Fixtures over the alphabet `ℕ`: the genome `[0, 1]` with one exact read `[0]` at its start, the
same genome with one exact read `[1]` grafted after its first letter, the same genome with one
read `[0, 0]` that differs from it at its second letter, and the genome
`[1, 1, 0]` with no reads, where deleting the end-of-string symbol from the Burrows–Wheeler
transform of the reverse merges two runs. The tests check the tree's parents, depths, upward and
outgoing labels, explicit XBWTs, the matched prefix lengths and error tails, and both run
theorems on these instances.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.GraftedReadsXBWT

open MathlibExt.Combinatorics.Tree.XBWT Cslib.Bioinformatics.Indexing.BWT
open Domains.Biology.ComputationalBiology.GraftedReadsXBWT

/-- The genome `[0, 1]`. -/
def G₂ : List ℕ := [0, 1]

/-- One exact read `[0]` aligned at the start of `G₂`. -/
def exactReads : List (AlignedRead G₂.length ℕ) := [⟨0, [0]⟩]

/-- One read `[0, 0]` aligned at the start of `G₂`; its second letter differs from `G₂`. -/
def errorReads : List (AlignedRead G₂.length ℕ) := [⟨0, [0, 0]⟩]

/-- One exact read `[1]` aligned after the first letter of `G₂`. -/
def shiftedReads : List (AlignedRead G₂.length ℕ) := [⟨1, [1]⟩]

/-- The vertex of the read grafted after the first letter of `G₂`. -/
def y₀ : GraftVertex G₂ shiftedReads := .inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

/-- The vertex of the exact read. -/
def x₀ : GraftVertex G₂ exactReads := .inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

/-- The first vertex of the read with an error. -/
def e₀ : GraftVertex G₂ errorReads := .inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

/-- The second vertex of the read with an error. -/
def e₁ : GraftVertex G₂ errorReads := .inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

/-- `sortedRotations t` is any listing of the rotation starts of `t` in strictly increasing
order of the rotations. -/
private theorem sortedRotations_eq_of {t l : List ℕ} (hp : l.Perm (List.range (t.length + 1)))
    (hs : l.Pairwise fun i j => (withSentinel t).rotate i < (withSentinel t).rotate j)
    (hinj : ∀ i ∈ l, ∀ j ∈ l, (withSentinel t).rotate i = (withSentinel t).rotate j → i = j) :
    sortedRotations t = l := by
  have hperm : (sortedRotations t).Perm l := by
    unfold sortedRotations
    exact (List.mergeSort_perm _ _).trans hp.symm
  exact List.Perm.eq_of_pairwise
    (fun a b ha hb h₁ h₂ => hinj a (hperm.subset ha) b hb (le_antisymm h₁ h₂))
    (pairwise_sortedRotations t) (hs.imp le_of_lt) hperm

/-- The transform of the reverse `[1, 0]` of `G₂`: `$10` sorts as `$10, 0$1, 10$`. -/
private theorem bwt_G₂ : bwt G₂.reverse = [↑(0 : ℕ), ↑(1 : ℕ), ⊥] := by
  rw [bwt, sortedRotations_eq_of (l := [2, 1, 0]) (by decide) (by decide) (by decide)]
  decide

/-! ## The grafted tree -/

example : Fintype.card (GraftVertex G₂ exactReads) = 4 := by decide
example : Fintype.card (GraftVertex G₂ errorReads) = 5 := by decide
example : Fintype.card (GraftVertex G₂ exactReads) ≠ 3 := by decide

example : (graftedTree G₂ exactReads).parent (.inl 0) = none := by decide
example : (graftedTree G₂ exactReads).parent (.inl 2) = some (.inl 1, 1) := by decide
example : (graftedTree G₂ exactReads).parent x₀ = some (.inl 0, 0) := by decide
example : (graftedTree G₂ errorReads).parent e₁ = some (e₀, 0) := by decide
example : (graftedTree G₂ errorReads).parent e₁ ≠ some (.inl 1, 0) := by decide
example : (graftedTree G₂ errorReads).depth e₁ = 2 := by decide
example : (graftedTree G₂ errorReads).depth (.inl 1) = 1 := by decide

-- The exact read vertex has the upward label of the trunk vertex at its depth.
example : (graftedTree G₂ exactReads).upLabel x₀ = [0] := by decide
example : (graftedTree G₂ exactReads).upLabel x₀ =
    (graftedTree G₂ exactReads).upLabel (.inl 1) := by decide
example : (graftedTree G₂ exactReads).upLabel (.inl 2) = [1, 0] := by decide
-- After the difference, the read vertex has an upward label off the trunk.
example : (graftedTree G₂ errorReads).upLabel e₁ = [0, 0] := by decide
example : (graftedTree G₂ errorReads).upLabel e₁ ≠
    (graftedTree G₂ errorReads).upLabel (.inl 2) := by decide

example : (graftedTree G₂ exactReads).outLabels (.inl 0) = {0, 0} := by decide
example : (graftedTree G₂ exactReads).outLabels (.inl 0) ≠ {0} := by decide
example : (graftedTree G₂ exactReads).outLabels (.inl 2) = 0 := by decide
example : (graftedTree G₂ errorReads).outLabels e₀ = {0} := by decide

-- A read grafted at the trunk vertex after the first letter, not at the root.
example : (graftedTree G₂ shiftedReads).parent y₀ = some (.inl 1, 1) := by decide
example : (graftedTree G₂ shiftedReads).parent y₀ ≠ some (.inl 0, 1) := by decide
example : (graftedTree G₂ shiftedReads).depth y₀ = 2 := by decide
example : (graftedTree G₂ shiftedReads).upLabel y₀ =
    (graftedTree G₂ shiftedReads).upLabel (.inl 2) := by decide

/-! ## Matched prefixes and error tails -/

example : matchLength G₂ ⟨0, [0, 0]⟩ = 1 := by decide
example : matchLength G₂ ⟨0, [0, 1]⟩ = 2 := by decide
example : matchLength G₂ ⟨0, [0, 0]⟩ ≠ 2 := by decide
example : errorTail G₂ ⟨0, [0, 0]⟩ = 1 := by decide
example : errorTail G₂ ⟨0, [0, 1]⟩ = 0 := by decide
example : errorTail G₂ ⟨0, [0, 0]⟩ ≠ 0 := by decide
-- A read that runs past the end of the genome: one matched letter, then two more.
example : errorTail G₂ ⟨1, [1, 0, 0]⟩ = 2 := by decide
example : errorTail G₂ ⟨0, [1]⟩ = 1 := by decide
example : meanErrorTail G₂ [⟨0, [0, 0]⟩, ⟨0, [0, 1]⟩] = 1 / 2 := by
  have h : ([⟨0, [0, 0]⟩, ⟨0, [0, 1]⟩] : List (AlignedRead G₂.length ℕ)).map (errorTail G₂) =
      [1, 0] := by decide
  rw [meanErrorTail, h]
  norm_num
example : meanErrorTail G₂ [⟨0, [0, 0]⟩, ⟨0, [0, 1]⟩] ≠ 1 := by
  have h : ([⟨0, [0, 0]⟩, ⟨0, [0, 1]⟩] : List (AlignedRead G₂.length ℕ)).map (errorTail G₂) =
      [1, 0] := by decide
  rw [meanErrorTail, h]
  norm_num
example : meanErrorTail G₂ [] = 0 := by simp [meanErrorTail]

example : errorTail G₂ ⟨0, [0, 1]⟩ = 0 := (errorTail_eq_zero_iff G₂ _).mpr (by decide)
example : ¬ ([0, 0] : List ℕ) <+: G₂.drop 0 := fun h =>
  absurd ((errorTail_eq_zero_iff G₂ ⟨0, [0, 0]⟩).mpr h) (by decide)
example : errorTail G₂ ⟨0, [0, 0]⟩ ≤ 2 - 1 := errorTail_le_of_take_eq G₂ _ (by decide) (by decide)

/-! ## Exact reads -/

/-- The outgoing labels listed for each vertex of `graftedTree G₂ exactReads`. -/
def exactOut (v : GraftVertex G₂ exactReads) : List ℕ :=
  if v = .inl 0 then [0, 0] else if v = .inl 1 then [1] else []

-- Vertices in the order of their upward labels `[] < [0] = [0] < [1, 0]`.
example : (graftedTree G₂ exactReads).IsXBWT [0, 0, 1] :=
  ⟨[.inl 0, .inl 1, x₀, .inl 2], exactOut, by decide, by decide, by decide, by decide,
    by decide⟩

example : runCount ((bwt G₂.reverse).filter (· ≠ ⊥)) = 2 := by
  rw [bwt_G₂]
  decide
example : runCount [0, 0, 1] = runCount ((bwt G₂.reverse).filter (· ≠ ⊥)) :=
  runCount_eq_of_isXBWT G₂ exactReads (by decide)
    ⟨[.inl 0, .inl 1, x₀, .inl 2], exactOut, by decide, by decide, by decide, by decide,
      by decide⟩

-- A listing in depth order with the read vertex last is not sorted by upward labels.
example : ¬ ([.inl 0, .inl 1, .inl 2, x₀] : List (GraftVertex G₂ exactReads)).Pairwise
    fun u v => (graftedTree G₂ exactReads).upLabel u ≤ (graftedTree G₂ exactReads).upLabel v := by
  decide

-- A word with a different run count is not an XBWT of the exact tree.
example : ¬ (graftedTree G₂ exactReads).IsXBWT [0, 1, 0] := fun h => by
  have := runCount_eq_of_isXBWT G₂ exactReads (by decide) h
  revert this
  rw [bwt_G₂]
  decide

/-! ## The end-of-string symbol

For the genome `[1, 1, 0]` with no reads, the transform of the reverse `[0, 1, 1]` is
`[1, ⊥, 1, 0]`, with four runs, and deleting `⊥` leaves `[1, 1, 0]`, with two. -/

/-- The genome `[1, 1, 0]`. -/
def G₃ : List ℕ := [1, 1, 0]

/-- No reads. -/
def noReads : List (AlignedRead G₃.length ℕ) := []

/-- The outgoing labels listed for each vertex of `graftedTree G₃ noReads`. -/
def pathOut (v : GraftVertex G₃ noReads) : List ℕ :=
  if v = .inl 0 then [1] else if v = .inl 1 then [1] else if v = .inl 2 then [0] else []

/-- The transform of the reverse `[0, 1, 1]` of `G₃`: `$011` sorts as `$011, 011$, 1$01, 11$0`. -/
private theorem bwt_G₃ : bwt G₃.reverse = [↑(1 : ℕ), ⊥, ↑(1 : ℕ), ↑(0 : ℕ)] := by
  rw [bwt, sortedRotations_eq_of (l := [3, 0, 2, 1]) (by decide) (by decide) (by decide)]
  decide

example : runCount (bwt G₃.reverse) = 4 := by
  rw [bwt_G₃]
  decide
example : runCount ((bwt G₃.reverse).filter (· ≠ ⊥)) = 2 := by
  rw [bwt_G₃]
  decide

-- Upward labels `[] < [0, 1, 1] < [1] < [1, 1]` order the trunk as `0, 3, 1, 2`.
example : (graftedTree G₃ noReads).IsXBWT [1, 1, 0] :=
  ⟨[.inl 0, .inl 3, .inl 1, .inl 2], pathOut, by decide, by decide, by decide, by decide,
    by decide⟩
example : runCount [1, 1, 0] = runCount ((bwt G₃.reverse).filter (· ≠ ⊥)) :=
  runCount_eq_of_isXBWT G₃ noReads (by decide)
    ⟨[.inl 0, .inl 3, .inl 1, .inl 2], pathOut, by decide, by decide, by decide, by decide,
      by decide⟩
example : runCount [1, 1, 0] ≠ runCount (bwt G₃.reverse) := by
  rw [bwt_G₃]
  decide
example : runCount [1, 1, 0] + 1 ≠ runCount (bwt G₃.reverse) := by
  rw [bwt_G₃]
  decide

/-! ## A read with an error -/

/-- The outgoing labels listed for each vertex of `graftedTree G₂ errorReads`. -/
def errorOut (v : GraftVertex G₂ errorReads) : List ℕ :=
  if v = .inl 0 then [0, 0] else if v = .inl 1 then [1] else if v = e₀ then [0] else []

-- The tie `[0] = [0]` between `inl 1` and `e₀` can be listed either way.
example : (graftedTree G₂ errorReads).IsXBWT [0, 0, 1, 0] :=
  ⟨[.inl 0, .inl 1, e₀, e₁, .inl 2], errorOut, by decide, by decide, by decide,
    by decide, by decide⟩
example : (graftedTree G₂ errorReads).IsXBWT [0, 0, 0, 1] :=
  ⟨[.inl 0, e₀, .inl 1, e₁, .inl 2], errorOut, by decide, by decide, by decide,
    by decide, by decide⟩

example : runCount [0, 0, 1, 0] ≤
    runCount ((bwt G₂.reverse).filter (· ≠ ⊥)) + 2 * (errorReads.map (errorTail G₂)).sum :=
  runCount_le_of_isXBWT G₂ errorReads
    ⟨[.inl 0, .inl 1, e₀, e₁, .inl 2], errorOut, by decide, by decide,
      by decide, by decide, by decide⟩
-- The error adds a run: the exact-read count does not hold for this XBWT.
example : runCount [0, 0, 1, 0] = runCount ((bwt G₂.reverse).filter (· ≠ ⊥)) + 1 := by
  rw [bwt_G₂]
  decide
example : (errorReads.map (errorTail G₂)).sum = 1 := by decide

example : ((runCount [0, 0, 1, 0] : ℚ) - runCount ((bwt G₂.reverse).filter (· ≠ ⊥))) /
    errorReads.length ≤ 2 * meanErrorTail G₂ errorReads :=
  runCount_sub_div_le_two_mul_meanErrorTail G₂ errorReads (by decide)
    ⟨[.inl 0, .inl 1, e₀, e₁, .inl 2], errorOut, by decide, by decide,
      by decide, by decide, by decide⟩
example : meanErrorTail G₂ errorReads = 1 := by
  have h : errorReads.map (errorTail G₂) = [1] := by decide
  rw [meanErrorTail, h]
  norm_num [errorReads]

end DomainsTest.Biology.ComputationalBiology.GraftedReadsXBWT
