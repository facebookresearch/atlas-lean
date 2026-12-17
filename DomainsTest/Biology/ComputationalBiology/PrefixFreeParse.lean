/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.PrefixFreeParse

/-!
# Examples of the genomic prefix-free parse

In `AAAA`, all three occurrences of the trigger `AA` count, including the overlapping ones.
The phrase `AAA` therefore occurs twice but has only one dictionary rank. In `CGT` the same
trigger never occurs, so the entire marked text is one phrase, as it is on the empty input.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.ComputationalBiology.PrefixFreeParse

open Domains.Biology.ComputationalBiology.PrefixFreeParse
open Cslib.Bioinformatics.Indexing.PrefixFreeParse
open Cslib.Bioinformatics.Indexing.PrefixFreeParse.Sym
open Cslib.Algorithms.Lean.SuffixArray

private abbrev A : Sym (Fin 4) := letter 0
private def motif : Set (List (Fin 4)) := {u | u = [0, 0]}
private instance : DecidablePred (· ∈ motif) := fun u => inferInstanceAs (Decidable (u = [0, 0]))
private def run : List (Fin 4) := [0, 0, 0, 0]

example : phraseOccurrences 2 motif run =
    [[start, A, A], [A, A, A], [A, A, A], [A, A, stop, stop]] := by decide

example : (dictionaryAndParse 2 motif run).1 =
    {[start, A, A], [A, A, A], [A, A, stop, stop]} := by decide

private theorem width_motif : ∀ e ∈ motif, e.length = 2 := fun e he => by
  change e = [0, 0] at he
  simp [he]

-- Certify ranks against a literal sorted list without reducing the library sort in the kernel.
private theorem ranks {w : ℕ} {E : Set (List (Fin 4))} [DecidablePred (· ∈ E)]
    {T : List (Fin 4)} (ds : List (List (Sym (Fin 4)))) (hs : ds.SortedLT)
    (hm : (phraseOccurrences w E T).toFinset = ds.toFinset) :
    (dictionaryAndParse w E T).2 = (phraseOccurrences w E T).map ds.idxOf := by
  have he : ds.toFinset.sort = ds := by
    have hp : ds.toFinset.sort.Perm ds :=
      (List.perm_ext_iff_of_nodup ds.toFinset.sortedLT_sort.nodup hs.nodup).mpr (by simp)
    exact List.Perm.eq_of_pairwise
      (fun a b _ _ (hab : a < b) (hba : b < a) => (lt_asymm hab hba).elim)
      ds.toFinset.sortedLT_sort.pairwise hs.pairwise hp
  change (phraseOccurrences w E T).map (phraseOccurrences w E T).toFinset.sort.idxOf = _
  rw [hm, he]

example : (dictionaryAndParse 2 motif run).2 = [0, 2, 2, 1] := by
  rw [ranks [[start, A, A], [A, A, stop, stop], [A, A, A]] (by decide) (by decide)]
  decide

example : prefixMap 2 motif run ((padded 2 run).drop 4) = [A, stop, stop] := by
  obtain ⟨_, _, h, _, _, _⟩ := scannedSuffixes run (by decide) width_motif
  exact ((h _ (List.drop_suffix 4 _) (by decide) _).mp ⟨by decide, by decide⟩).symm

example : suffixArray (run.map letter ++ [stop]) = [4, 3, 2, 1, 0] := by
  obtain ⟨_, _, _, _, h, _⟩ := scannedSuffixes run (by decide) width_motif
  exact ((h [4, 3, 2, 1, 0] (by decide)).mp (by decide)).symm

example : phraseOccurrences 2 motif [1, 2, 3] =
    [[start, letter 1, letter 2, letter 3, stop, stop]] := by decide

example : phraseOccurrences 2 motif [] = [[start, stop, stop]] := by decide

example : [start, A, A, A] ∉ (dictionaryAndParse 2 motif run).1 := by decide

-- Width-two base-4 fingerprints divisible by three trigger at TA and CG in TACGTA.
private def residue (u : List (Fin 4)) : Bool :=
  u.length == 2 && (u.foldl (fun h a => 4 * h + a.val) 0) % 3 == 0

private abbrev residues : Set (List (Fin 4)) := {u | residue u = true}
private instance : DecidablePred (· ∈ residues) := fun u => inferInstanceAs (Decidable (residue u))

example : phraseOccurrences 2 residues [3, 0, 1, 2, 3, 0] =
    [[start, letter 3, A], [letter 3, A, letter 1, letter 2], [letter 1, letter 2, letter 3, A],
      [letter 3, A, stop, stop]] := by decide

example : (dictionaryAndParse 2 residues [3, 0, 1, 2, 3, 0]).2 = [0, 3, 1, 2] := by
  rw [ranks [[start, letter 3, A], [letter 1, letter 2, letter 3, A], [letter 3, A, stop, stop],
    [letter 3, A, letter 1, letter 2]] (by decide) (by decide)]
  decide

example :
    let D := (dictionaryAndParse 2 motif run).1
    let S := (D.biUnion fun d => d.tails.toFinset).filter fun s => 2 < s.length
    ∃! s, s ∈ S ∧ s <+: (padded 2 run).drop 1 := by
  obtain ⟨_, _, h, _, _, _⟩ := scannedSuffixes run (by decide) width_motif
  have hpre := h _ (List.drop_suffix 1 (padded 2 run)) (by decide)
  exact ⟨_, (hpre _).mpr rfl, fun s hs => (hpre s).mp hs⟩

end DomainsTest.Biology.ComputationalBiology.PrefixFreeParse
