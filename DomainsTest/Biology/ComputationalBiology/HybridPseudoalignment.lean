/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HybridPseudoalignment
import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests for hybrid pseudoalignment and key k-mers of a colored de Bruijn graph

Concrete positive and negative examples for every definition of
`Domains.Biology.ComputationalBiology.HybridPseudoalignment`, over the four nucleotides:

* the three input strings of Figure 2 of the source, `TGTTTGCTATCAC` (color `0`),
  `TTGCTATCTGA` (color `1`) and `ACGTACTATCACTT` (color `2`), without reverse complements, with
  `k = 5`: the de Bruijn graph has `19` nodes, and its key `k`-mers are `TTTGC` (by Case 1),
  `ATCAC`, `TCTGA` and `CACTT` (by Case 2), `GCTAT` and `ACTAT` (by Case 3) and `CTATC` (by
  Case 4), while the word `AAAAA`, no node, is no key `k`-mer;
* the strings `AACGTT` and `GACGTA` with `k = 3`, where the merge `ACG` (in-degree `2`,
  out-degree `1`) is no key `k`-mer and the branch `CGT` (in-degree `1`, out-degree `2`) is one;
* the strings `ACGT` and `CGTA` with `k = 3`, where `CGT` is the last `k`-mer of one and the first
  of the other, a key `k`-mer by Case 2 only;
* forward walks to key `k`-mers in the first graph, and lists that fail exactly one of the four
  conditions of such a walk;
* the query `GTGCTATCACT`, whose `7` `k`-mers include `6` found in the database, of which `5`, `3`
  and `4` lie in the references of colors `0`, `1` and `2`, so that the threshold and hybrid
  methods differ at `τ = 5/6`; the query `TGTTTGCTAA`, whose last `k`-mer lies in no reference,
  so that the intersection method and the hybrid method with `τ = 1` report color `0` while the
  threshold method with `τ = 1` does not; the query `CTATCTATC`, whose `k`-mer `CTATC` counts
  twice; the query `TTTGCTATC`, whose first `k`-mer lies only in the reference of color `0`; and
  the query `AAAAA`, whose only `k`-mer lies in no reference, so that the intersection method
  reports every color;
* the references `AACG` and `CGTA` with their reverse complements and `k = 3`, where `ACG` lies
  in the first reference and in the reverse complement of the second.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.HybridPseudoalignment

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)
open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn (rc)
open Domains.Biology.ComputationalBiology.HybridPseudoalignment

/-- Nucleotides for the examples. -/
inductive Nuc where
  | A
  | C
  | G
  | T
  deriving DecidableEq

open Nuc

/-- Watson–Crick complement of a nucleotide. -/
def Nuc.comp : Nuc → Nuc
  | A => T
  | C => G
  | G => C
  | T => A

/-- Complementing a nucleotide twice gives it back. -/
theorem Nuc.comp_involutive : Function.Involutive Nuc.comp := by
  intro a
  cases a <;> rfl

/-- The three input strings of Figure 2 of the source, with colors `0`, `1` and `2`. -/
def fig2 : List (Fin 3 × List Nuc) :=
  [(0, [T, G, T, T, T, G, C, T, A, T, C, A, C]),
    (1, [T, T, G, C, T, A, T, C, T, G, A]),
    (2, [A, C, G, T, A, C, T, A, T, C, A, C, T, T])]

/-- The query `GTGCTATCACT`. -/
def q₁ : List Nuc := [G, T, G, C, T, A, T, C, A, C, T]

/-- The query `TGTTTGCTAA`. -/
def q₂ : List Nuc := [T, G, T, T, T, G, C, T, A, A]

/-- The query `CTATCTATC`. -/
def q₃ : List Nuc := [C, T, A, T, C, T, A, T, C]

/-- The query `TTTGCTATC`. -/
def q₄ : List Nuc := [T, T, T, G, C, T, A, T, C]

/-! ### `nodes` -/

example : (nodes 5 fig2).card = 19 := by decide

example : [C, T, A, T, C] ∈ nodes 5 fig2 := by decide

example : [A, C, G, T, A] ∈ nodes 5 fig2 := by decide

example : [C, A, C, T, T] ∈ nodes 5 fig2 := by decide

example : [A, T, C, T, G] ∈ nodes 5 fig2 := by decide

example : [T, G, T, T] ∉ nodes 5 fig2 := by decide

example : [T, G, C, T, A, T] ∉ nodes 5 fig2 := by decide

example : [A, A, A, A, A] ∉ nodes 5 fig2 := by decide

/-! ### `colorSet` -/

example : colorSet 5 fig2 [C, T, A, T, C] = {0, 1, 2} := by decide

example : colorSet 5 fig2 [G, C, T, A, T] = {0, 1} := by decide

example : colorSet 5 fig2 [A, T, C, A, C] = {0, 2} := by decide

example : colorSet 5 fig2 [T, C, T, G, A] = {1} := by decide

example : colorSet 5 fig2 [A, C, G, T, A] = {2} := by decide

example : colorSet 5 fig2 [T, G, T, T, T] = {0} := by decide

example : colorSet 5 fig2 [A, A, A, A, A] = ∅ := by decide

example : colorSet 5 fig2 [C, T, A, T] = ∅ := by decide

/-! ### `IsFirstKmer` and `IsLastKmer` -/

example : IsFirstKmer 5 fig2 [T, G, T, T, T] := by decide

example : IsFirstKmer 5 fig2 [T, T, G, C, T] := by decide

example : IsFirstKmer 5 fig2 [A, C, G, T, A] := by decide

example : ¬IsFirstKmer 5 fig2 [G, T, T, T, G] := by decide

example : ¬IsFirstKmer 5 fig2 [T, C, T, G, A] := by decide

example : IsLastKmer 5 fig2 [A, T, C, A, C] := by decide

example : IsLastKmer 5 fig2 [T, C, T, G, A] := by decide

example : IsLastKmer 5 fig2 [C, A, C, T, T] := by decide

example : ¬IsLastKmer 5 fig2 [T, G, T, T, T] := by decide

example : ¬IsLastKmer 5 fig2 [T, A, T, C, A] := by decide

/-! ### `IsKeyKmer` and `keyKmers` -/

-- Case 1: the out-neighbour `TTGCT` is the first `k`-mer of `TTGCTATCTGA`.
example : IsKeyKmer 5 fig2 [T, T, T, G, C] := by decide

-- Case 2: the last `k`-mers of the three strings.
example : IsKeyKmer 5 fig2 [A, T, C, A, C] := by decide

example : IsKeyKmer 5 fig2 [T, C, T, G, A] := by decide

example : IsKeyKmer 5 fig2 [C, A, C, T, T] := by decide

-- Case 3: the out-neighbour `CTATC` has in-degree `2`.
example : IsKeyKmer 5 fig2 [G, C, T, A, T] := by decide

example : IsKeyKmer 5 fig2 [A, C, T, A, T] := by decide

-- Case 4: `CTATC` has out-degree `2`.
example : IsKeyKmer 5 fig2 [C, T, A, T, C] := by decide

example : ¬IsKeyKmer 5 fig2 [T, G, T, T, T] := by decide

example : ¬IsKeyKmer 5 fig2 [T, T, G, C, T] := by decide

example : ¬IsKeyKmer 5 fig2 [T, G, C, T, A] := by decide

example : ¬IsKeyKmer 5 fig2 [T, A, T, C, A] := by decide

example : ¬IsKeyKmer 5 fig2 [A, T, C, T, G] := by decide

example : ¬IsKeyKmer 5 fig2 [T, C, A, C, T] := by decide

example : ¬IsKeyKmer 5 fig2 [A, C, G, T, A] := by decide

-- A word that is not a node is no key `k`-mer.
example : ¬IsKeyKmer 5 fig2 [A, A, A, A, A] := by decide

-- `CGT` is the last `k`-mer of `ACGT` and the first of `CGTA`, a key `k`-mer by Case 2 only.
example : IsKeyKmer 3 [((0 : Fin 2), [A, C, G, T]), (1, [C, G, T, A])] [C, G, T] := by decide

example : keyKmers 5 fig2 =
    {[T, T, T, G, C], [A, T, C, A, C], [T, C, T, G, A], [C, A, C, T, T],
      [G, C, T, A, T], [A, C, T, A, T], [C, T, A, T, C]} := by
  decide

/-- Two strings that branch after `ACG`: with `k = 3`, the node `ACG` has in-degree `2` and
out-degree `1`, and the node `CGT` has in-degree `1` and out-degree `2`. -/
def branch : List (Fin 2 × List Nuc) :=
  [(0, [A, A, C, G, T, T]), (1, [G, A, C, G, T, A])]

-- Case 3 at the merge `ACG`.
example : IsKeyKmer 3 branch [A, A, C] := by decide

example : IsKeyKmer 3 branch [G, A, C] := by decide

-- Case 4 at the branch `CGT`, whose in-degree is `1`.
example : IsKeyKmer 3 branch [C, G, T] := by decide

-- The merge `ACG` has in-degree `2` but is no key `k`-mer.
example : ¬IsKeyKmer 3 branch [A, C, G] := by decide

example : keyKmers 3 branch = {[A, A, C], [G, A, C], [C, G, T], [G, T, T], [G, T, A]} := by decide

/-! ### `IsWalkToKey` -/

example : IsWalkToKey 5 fig2 [[T, G, T, T, T], [G, T, T, T, G], [T, T, T, G, C]] := by decide

example : IsWalkToKey 5 fig2 [[T, T, T, G, C]] := by decide

example : IsWalkToKey 5 fig2
    [[A, C, G, T, A], [C, G, T, A, C], [G, T, A, C, T], [T, A, C, T, A], [A, C, T, A, T]] := by
  decide

-- The empty list is no walk.
example : ¬IsWalkToKey 5 fig2 [] := by decide

-- `TGTTT → TTTGC` is no edge.
example : ¬IsWalkToKey 5 fig2 [[T, G, T, T, T], [T, T, T, G, C]] := by decide

-- The walk passes the key `k`-mer `TTTGC` before it stops.
example : ¬IsWalkToKey 5 fig2
    [[T, T, T, G, C], [T, T, G, C, T], [T, G, C, T, A], [G, C, T, A, T]] := by
  decide

-- The walk stops before a key `k`-mer.
example : ¬IsWalkToKey 5 fig2 [[T, G, T, T, T], [G, T, T, T, G]] := by decide

-- The walk passes the key `k`-mer `GCTAT` just before it stops.
example : ¬IsWalkToKey 5 fig2
    [[T, T, G, C, T], [T, G, C, T, A], [G, C, T, A, T], [C, T, A, T, C]] := by
  decide

-- The first `k`-mer `TGTTT` is no key `k`-mer, so a walk cannot stop there.
example : ¬IsWalkToKey 5 fig2 [[T, G, T, T, T]] := by decide

-- `ATTTG → TTTGC` overlaps, but `ATTTG` is no node.
example : ¬IsWalkToKey 5 fig2 [[A, T, T, T, G], [T, T, T, G, C]] := by decide

/-! ### `foundKmers` and `hitCount` -/

example : (kmers 5 q₁).length = 7 := by decide

example : foundKmers 5 fig2 q₁ =
    [[T, G, C, T, A], [G, C, T, A, T], [C, T, A, T, C],
      [T, A, T, C, A], [A, T, C, A, C], [T, C, A, C, T]] := by
  decide

example : foundKmers 5 fig2 q₂ =
    [[T, G, T, T, T], [G, T, T, T, G], [T, T, T, G, C],
      [T, T, G, C, T], [T, G, C, T, A]] := by
  decide

-- `CTATC` occurs twice in the query `CTATCTATC`, and both occurrences are kept.
example : foundKmers 5 fig2 q₃ = [[C, T, A, T, C], [T, A, T, C, T], [C, T, A, T, C]] := by decide

example : hitCount 5 fig2 (foundKmers 5 fig2 q₁) 0 = 5 := by decide

example : hitCount 5 fig2 (foundKmers 5 fig2 q₁) 1 = 3 := by decide

example : hitCount 5 fig2 (foundKmers 5 fig2 q₁) 2 = 4 := by decide

example : hitCount 5 fig2 (kmers 5 q₁) 2 = 4 := by decide

example : hitCount 5 fig2 [[C, T, A, T, C], [C, T, A, T, C], [T, G, T, T, T]] 0 = 3 := by decide

example : hitCount 5 fig2 [[C, T, A, T, C], [C, T, A, T, C], [T, G, T, T, T]] 1 = 2 := by decide

/-! ### `PresenceAtLeast`, `ThresholdReports`, `HybridReports` and `IntersectionReports` -/

example : PresenceAtLeast 5 fig2 (2 / 3 : ℚ)
    [[C, T, A, T, C], [C, T, A, T, C], [T, G, T, T, T]] 1 := by
  decide +kernel

example : ¬PresenceAtLeast 5 fig2 (3 / 4 : ℚ)
    [[C, T, A, T, C], [C, T, A, T, C], [T, G, T, T, T]] 1 := by
  decide +kernel

example : HybridReports 5 fig2 (5 / 6 : ℚ) q₁ 0 := by decide +kernel

example : ¬HybridReports 5 fig2 (5 / 6 : ℚ) q₁ 2 := by decide +kernel

example : HybridReports 5 fig2 (2 / 3 : ℚ) q₁ 2 := by decide +kernel

example : ¬HybridReports 5 fig2 (2 / 3 : ℚ) q₁ 1 := by decide +kernel

example : ThresholdReports 5 fig2 (5 / 7 : ℚ) q₁ 0 := by decide +kernel

example : ¬ThresholdReports 5 fig2 (5 / 6 : ℚ) q₁ 0 := by decide +kernel

example : ThresholdReports 5 fig2 (4 / 7 : ℚ) q₁ 2 := by decide +kernel

example : ¬ThresholdReports 5 fig2 (4 / 7 : ℚ) q₁ 1 := by decide +kernel

example : ¬IntersectionReports 5 fig2 q₁ 0 := by decide

example : ¬IntersectionReports 5 fig2 q₁ 1 := by decide

example : IntersectionReports 5 fig2 q₂ 0 := by decide

example : ¬IntersectionReports 5 fig2 q₂ 1 := by decide

example : HybridReports 5 fig2 (1 : ℚ) q₂ 0 := by decide +kernel

example : ¬HybridReports 5 fig2 (1 : ℚ) q₂ 1 := by decide +kernel

example : ¬ThresholdReports 5 fig2 (1 : ℚ) q₂ 0 := by decide +kernel

-- In the query `CTATCTATC`, the repeated `k`-mer `CTATC` counts twice.
example : ThresholdReports 5 fig2 (3 / 5 : ℚ) q₃ 1 := by decide +kernel

example : HybridReports 5 fig2 (2 / 3 : ℚ) q₃ 0 := by decide +kernel

-- The first `k`-mer `TTTGC` of the query `TTTGCTATC` lies only in the reference of color `0`.
example : IntersectionReports 5 fig2 q₄ 0 := by decide

example : ¬IntersectionReports 5 fig2 q₄ 1 := by decide

-- No `k`-mer of `AAAAA` lies in a reference, so the intersection method reports every color.
example : IntersectionReports 5 fig2 [A, A, A, A, A] 0 := by decide

/-! ### `rc` and `referenceDatabase` -/

/-- The references `AACG` and `CGTA`. -/
def refs : Fin 2 → List Nuc
  | 0 => [A, A, C, G]
  | 1 => [C, G, T, A]

example : rc Nuc.comp [A, A, C, G] = [C, G, T, T] := by decide

example : referenceDatabase Nuc.comp refs =
    [(0, [A, A, C, G]), (0, [C, G, T, T]), (1, [C, G, T, A]), (1, [T, A, C, G])] := by
  decide

example : colorSet 3 (referenceDatabase Nuc.comp refs) [A, C, G] = {0, 1} := by decide

example : colorSet 3 (referenceDatabase Nuc.comp refs) [G, T, T] = {0} := by decide

example : colorSet 3 (referenceDatabase Nuc.comp refs) [T, A, C] = {1} := by decide

example : colorSet 3 (referenceDatabase Nuc.comp refs) [C, C, C] = ∅ := by decide

-- `GTT` is a `3`-mer of the reverse complement of `AACG` only.
example : (0 : Fin 2) ∈ colorSet 3 (referenceDatabase Nuc.comp refs) [G, T, T] :=
  (mem_colorSet_referenceDatabase Nuc.comp_involutive).2 (Or.inr (by decide))

end DomainsTest.Biology.ComputationalBiology.HybridPseudoalignment
