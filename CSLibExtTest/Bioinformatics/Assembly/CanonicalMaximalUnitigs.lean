/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CanonicalMaximalUnitigs

/-!
# Tests for canonical maximal unitigs

Concrete multisets of reads over the binary alphabet `Fin 2` and the DNA alphabet `Fin 4`
(`A, C, G, T` as `0, 1, 2, 3`, complemented by `Fin.rev`, so `A ↔ T` and `C ↔ G`) exercise the
occurrence counts, the prefixes and suffixes, the reliable `k`-mers
(`KmerEvaluation.reliableKmers`), and each condition of the string-centric definitions, with one
set failing exactly one condition for each condition; four examples apply
`isMaximalUnitigSet_iff` to the reliable `k`-mers.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.CanonicalMaximalUnitigs

/-! ### Occurrence counts -/

-- Overlapping occurrences count separately, and so do repeated reads.
example : occ [0, 0] ({[0, 0, 0], [0, 0], [1, 0]} : Multiset (List (Fin 2))) = 3 := by decide
example : occ [0, 0] ({[0, 0, 0, 0]} : Multiset (List (Fin 2))) = 3 := by decide
example : occ [0, 1] ({[0, 1], [0, 1], [1, 1]} : Multiset (List (Fin 2))) = 2 := by decide
example : occ [0, 1, 1] ({[0, 1]} : Multiset (List (Fin 2))) = 0 := by decide

-- `[0, 0]` and `[1, 1]` are reverse complements in the binary alphabet; `[0, 1]` is its own.
example : occCn Fin.rev [0, 0] ({[0, 0, 1, 1, 1]} : Multiset (List (Fin 2))) = 3 := by decide
example : occCn Fin.rev [0, 1] ({[0, 1, 0, 1]} : Multiset (List (Fin 2))) = 2 := by decide
-- ACG and its reverse complement CGT both occur in ACGT.
example : occCn Fin.rev [0, 1, 2] ({[0, 1, 2, 3]} : Multiset (List (Fin 4))) = 2 := by decide

example : app [0, 0] ({[0, 0, 0]} : Multiset (List (Fin 2))) = 1 := by decide
example : app [1] ({[0, 0]} : Multiset (List (Fin 2))) = 0 := by decide
example : appCn Fin.rev [1, 1] ({[0, 0, 0]} : Multiset (List (Fin 2))) = 1 := by decide
example : appCn Fin.rev [1, 0] ({[0, 0, 0]} : Multiset (List (Fin 2))) = 0 := by decide

/-! ### Prefixes, suffixes and reliable `k`-mers -/

example : ends 2 ({[0, 1, 1, 0]} : Finset (List (Fin 2))) = {[0, 1], [1, 0]} := by decide
example : ends 1 ({[0, 1, 1], [1, 0]} : Finset (List (Fin 2))) = {[0], [1]} := by decide

example : OnlyAtEnds [0, 1] ({[0, 1, 1, 0, 1]} : Finset (List (Fin 2))) := by decide
example : ¬OnlyAtEnds [1, 1] ({[0, 0], [0, 1, 1, 0]} : Finset (List (Fin 2))) := by decide
-- The empty string occurs at every position, so only strings of length at most one pass.
example : ¬OnlyAtEnds ([] : List (Fin 2)) {[0, 1]} := by decide

example : KmerEvaluation.reliableKmers 3 ({[0, 0, 1, 1]} : Multiset (List (Fin 2))) 1 =
    {[0, 0, 1], [0, 1, 1]} := by
  decide
example : KmerEvaluation.reliableKmers 3 ({[0, 0, 1, 1], [0, 0, 1]} : Multiset (List (Fin 2))) 2 =
    {[0, 0, 1]} := by
  decide
-- A `k`-mer above the threshold stays reliable, and `000` reaches the threshold `3` in one read.
example : KmerEvaluation.reliableKmers 3 ({[0, 0, 1, 1], [0, 0, 1]} : Multiset (List (Fin 2))) 1 =
    {[0, 0, 1], [0, 1, 1]} := by
  decide
example : KmerEvaluation.reliableKmers 3 ({[0, 0, 0, 0, 0], [0, 0, 1]} : Multiset (List (Fin 2)))
    3 = {[0, 0, 0]} := by
  decide

/-! ### Maximal unitigs without reverse complements, `k = 3` -/

-- The path `00 → 01 → 11` is one maximal unitig.
example : IsMaximalUnitigSet 3 1 ({[0, 0, 1, 1]} : Multiset (List (Fin 2))) {[0, 0, 1, 1]} := by
  decide
-- A repeated read changes no unitig.
example : IsMaximalUnitigSet 3 1 ({[0, 0, 1, 1], [0, 0, 1, 1]} : Multiset (List (Fin 2)))
    {[0, 0, 1, 1]} := by
  decide
-- A read shorter than `k` contributes no `3`-mer.
example : IsMaximalUnitigSet 3 1 ({[0, 0, 1, 1], [1, 0]} : Multiset (List (Fin 2)))
    {[0, 0, 1, 1]} := by
  decide
-- With threshold `2` only `001` is reliable.
example : IsMaximalUnitigSet 3 2 ({[0, 0, 1, 1], [0, 0, 1]} : Multiset (List (Fin 2)))
    {[0, 0, 1]} := by
  decide
-- The node `01` has in-degree two, so the three edges are three maximal unitigs.
example : IsMaximalUnitigSet 3 1 ({[0, 0, 1, 1], [1, 0, 1]} : Multiset (List (Fin 2)))
    {[0, 0, 1], [1, 0, 1], [0, 1, 1]} := by
  decide
-- Fails only condition 0: the string `[1, 0]` is one letter shorter than `k`.
example : ¬IsMaximalUnitigSet 3 1 ({[0, 0, 1, 1]} : Multiset (List (Fin 2)))
    {[0, 0, 1, 1], [1, 0]} := by
  decide
-- Fail only condition 1, in each direction and with threshold `2`.
example : ¬IsMaximalUnitigSet 3 1 ({[0, 0, 1]} : Multiset (List (Fin 2))) {[0, 0, 1, 1]} := by
  decide
example : ¬IsMaximalUnitigSet 3 1 ({[0, 0, 1, 1]} : Multiset (List (Fin 2))) {[0, 0, 1]} := by
  decide
example : ¬IsMaximalUnitigSet 3 2 ({[0, 0, 1, 1], [0, 0, 1]} : Multiset (List (Fin 2)))
    {[0, 0, 1, 1]} := by
  decide
-- Fails only condition 2: `0011` runs through the branching node `01`.
example : ¬IsMaximalUnitigSet 3 1 ({[0, 0, 1, 1], [1, 0, 1]} : Multiset (List (Fin 2)))
    {[0, 0, 1, 1], [1, 0, 1]} := by
  decide
-- Fail only condition 3: a split at the non-branching node `01`, and the cycle `00 → 01 → 10 → 00`.
example : ¬IsMaximalUnitigSet 3 1 ({[0, 0, 1, 1]} : Multiset (List (Fin 2)))
    {[0, 0, 1], [0, 1, 1]} := by
  decide
example : ¬IsMaximalUnitigSet 3 1 ({[0, 0, 1, 0, 0]} : Multiset (List (Fin 2)))
    {[0, 0, 1, 0, 0]} := by
  decide

/-! ### Maximal unitigs read off the reliable `k`-mers, `k = 3` -/

-- Through `isMaximalUnitigSet_iff`, the unitigs of the reliable `3`-mers of `0011` spell `0011`,
-- and none of them is circular.
example : (CompactedDeBruijn.unitigs
    (KmerEvaluation.reliableKmers 3 ({[0, 0, 1, 1]} : Multiset (List (Fin 2))) 1)).image
      DeBruijn.spell = {[0, 0, 1, 1]} :=
  ((isMaximalUnitigSet_iff (by decide) (by decide)).1 (by decide)).2.symm
example : ∀ p, CompactedDeBruijn.IsUnitig
    (KmerEvaluation.reliableKmers 3 ({[0, 0, 1, 1]} : Multiset (List (Fin 2))) 1) p →
      ¬CompactedDeBruijn.IsCircular
        (KmerEvaluation.reliableKmers 3 ({[0, 0, 1, 1]} : Multiset (List (Fin 2))) 1) p :=
  ((isMaximalUnitigSet_iff (U := {[0, 0, 1, 1]}) (by decide) (by decide)).1 (by decide)).1
-- With threshold `2` the only reliable `3`-mer `001` spells the only unitig.
example : (CompactedDeBruijn.unitigs
    (KmerEvaluation.reliableKmers 3 ({[0, 0, 1, 1], [0, 0, 1]} : Multiset (List (Fin 2))) 2)).image
      DeBruijn.spell = {[0, 0, 1]} :=
  ((isMaximalUnitigSet_iff (by decide) (by decide)).1 (by decide)).2.symm
-- The branching node `01` splits the reliable `3`-mers of `0011` and `101` into three unitigs.
example : (CompactedDeBruijn.unitigs
    (KmerEvaluation.reliableKmers 3 ({[0, 0, 1, 1], [1, 0, 1]} : Multiset (List (Fin 2))) 1)).image
      DeBruijn.spell = {[0, 0, 1], [1, 0, 1], [0, 1, 1]} :=
  ((isMaximalUnitigSet_iff (by decide) (by decide)).1 (by decide)).2.symm

/-! ### Canonical maximal unitigs of DNA reads, `k = 3` -/

-- AACC is one canonical maximal unitig; with its reverse complement GGTT as a second read, each
-- canonical `3`-mer occurs twice, so the threshold `2` keeps it.
example : IsCanonicalMaximalUnitigSet Fin.rev 3 1 ({[0, 0, 1, 1]} : Multiset (List (Fin 4)))
    {[0, 0, 1, 1]} := by
  decide
example : IsCanonicalMaximalUnitigSet Fin.rev 3 2
    ({[0, 0, 1, 1], [2, 2, 3, 3]} : Multiset (List (Fin 4))) {[0, 0, 1, 1]} := by
  decide
-- The read CCA adds the `3`-mer CCA once, below the threshold `2`, so AACC still ends at CC.
example : IsCanonicalMaximalUnitigSet Fin.rev 3 2
    ({[0, 0, 1, 1], [2, 2, 3, 3], [1, 1, 0]} : Multiset (List (Fin 4))) {[0, 0, 1, 1]} := by
  decide
-- In ACAGT, AC and its reverse complement GT occur only at the ends; the read CT is shorter than
-- `k` and contributes no `3`-mer.
example : IsCanonicalMaximalUnitigSet Fin.rev 3 1 ({[0, 1, 0, 2, 3]} : Multiset (List (Fin 4)))
    {[0, 1, 0, 2, 3]} := by
  decide
example : IsCanonicalMaximalUnitigSet Fin.rev 3 1
    ({[0, 0, 1, 1], [1, 3]} : Multiset (List (Fin 4))) {[0, 0, 1, 1]} := by
  decide
-- Fails only condition 0: the palindrome ACGT is its own reverse complement.
example : ¬IsCanonicalMaximalUnitigSet Fin.rev 3 1 ({[0, 1, 2, 3]} : Multiset (List (Fin 4)))
    {[0, 1, 2, 3]} := by
  decide
-- Fails only condition 0: AAC and its reverse complement GTT are both in the set.
example : ¬IsCanonicalMaximalUnitigSet Fin.rev 3 1
    ({[0, 0, 1], [2, 3, 3]} : Multiset (List (Fin 4))) {[0, 0, 1], [2, 3, 3]} := by
  decide
-- Fails only condition 0: the string CA is one letter shorter than `k`.
example : ¬IsCanonicalMaximalUnitigSet Fin.rev 3 1 ({[0, 0, 1, 1]} : Multiset (List (Fin 4)))
    {[0, 0, 1, 1], [1, 0]} := by
  decide
-- Fail only condition 1.
example : ¬IsCanonicalMaximalUnitigSet Fin.rev 3 1 ({[0, 0, 1, 1]} : Multiset (List (Fin 4)))
    {[0, 0, 1]} := by
  decide
example : ¬IsCanonicalMaximalUnitigSet Fin.rev 3 2 ({[0, 0, 1, 1]} : Multiset (List (Fin 4)))
    {[0, 0, 1, 1]} := by
  decide
-- Fails only condition 2: AC occurs inside AACC, and its reverse complement GT starts GTC.
example : ¬IsCanonicalMaximalUnitigSet Fin.rev 3 1
    ({[0, 0, 1, 1], [2, 3, 1]} : Multiset (List (Fin 4))) {[0, 0, 1, 1], [2, 3, 1]} := by
  decide
-- GTC is the reverse complement of GAC, a second edge into AC, so AAC and ACC end at AC.
example : IsCanonicalMaximalUnitigSet Fin.rev 3 1
    ({[0, 0, 1], [0, 1, 1], [2, 3, 1]} : Multiset (List (Fin 4)))
    {[0, 0, 1], [0, 1, 1], [2, 3, 1]} := by
  decide
-- With the complement map sending both letters to `0`, which is not an involution, the reverse
-- complement of `10`, `01` and `11` is `00`: each set fails only condition 2, through `00` inside
-- `1001`, and through `01` and `11` inside `00110`.
example : ¬IsCanonicalMaximalUnitigSet (fun _ : Fin 2 => 0) 3 1
    ({[1, 0, 0, 1]} : Multiset (List (Fin 2))) {[1, 0, 0, 1]} := by
  decide
example : ¬IsCanonicalMaximalUnitigSet (fun _ : Fin 2 => 0) 3 1
    ({[0, 0, 1, 1, 0]} : Multiset (List (Fin 2))) {[0, 0, 1, 1, 0]} := by
  decide
-- Fails only condition 3: a split at the non-branching node AC.
example : ¬IsCanonicalMaximalUnitigSet Fin.rev 3 1 ({[0, 0, 1, 1]} : Multiset (List (Fin 4)))
    {[0, 0, 1], [0, 1, 1]} := by
  decide

end Cslib.Bioinformatics.Assembly.CanonicalMaximalUnitigs
