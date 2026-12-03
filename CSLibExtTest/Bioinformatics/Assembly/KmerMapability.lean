/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Assembly.KmerMapability

/-! # Tests for positional k-mer mapability -/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.KmerMapability

open Cslib.Algorithms.Lean.StringMatching

-- Neither the positional counts nor the extension criterion need decidable equality on indices.
private theorem arbitrary_index {ι : Type*} [Fintype ι] (genome : ι → List (Fin 4)) :
    mapability [0, 1] genome 0 = exactMapability [0, 1] genome ∧
      (exactMapability [0] genome = exactMapability [0, 1] genome ↔
        ∀ j p, MatchAt [0] (genome j) p → MatchAt [0, 1] (genome j) p) :=
  ⟨mapability_zero _ _, unambiguous_extension_iff (by decide) genome⟩

-- Encode A, C, G, T by 0, 1, 2, 3 in a finite four-letter alphabet.
private abbrev Base := Fin 4
private abbrev A : Base := 0
private abbrev C : Base := 1
private abbrev G : Base := 2
private abbrev T : Base := 3

private def genome : Bool → List Base
  | false => [A, C, G, A, C, G]
  | true => [A, T]

private theorem exact_ac : exactOccurrences [A, C] genome = {(false, 0), (false, 3)} ∧
    exactMapability [A, C] genome = 2 := by decide

-- The one-mismatch hit at AT is on another string; the CG and GA windows differ twice.
private theorem oneMismatch_ac : mismatchOccurrences [A, C] genome 1 =
    {(false, 0), (false, 3), (true, 0)} ∧ mapability [A, C] genome 1 = 3 := by decide

private theorem ball_count : (hammingBall [A, C] 1).card = 7 ∧
    (∑ t ∈ hammingBall [A, C] 1, exactMapability t genome) = 3 := by decide

private theorem ball_agrees : mapability [A, C] genome 1 =
    ∑ t ∈ hammingBall [A, C] 1, exactMapability t genome :=
  mapability_eq_sum_exactMapability _ _ _

private theorem ordered_map : mapabilityMap [A, C, G, A] genome 2 0 = [2, 2, 1] := by decide

private theorem unambiguous_ac : exactMapability [A, C] genome = 2 ∧
    exactMapability [A, C, G] genome = 2 := by decide

private theorem all_ac_extend (j : Bool) (p : ℕ) (h : MatchAt [A, C] (genome j) p) :
    MatchAt [A, C, G] (genome j) p :=
  (unambiguous_extension_iff (s := [A, C]) (r := [A, C, G]) (by decide) genome).mp
    (unambiguous_ac.1.trans unambiguous_ac.2.symm) j p h

-- Precisely the A on the second string does not continue as AC.
private theorem ambiguous_a : exactMapability [A] genome - exactMapability [A, C] genome = 1 ∧
    exactOccurrences [A] genome \ exactOccurrences [A, C] genome = {(true, 0)} := by decide

-- The unique internal C is at offset one, not at the start of ACG.
private theorem inside_acg (j : Bool) (p : ℕ) (hc : MatchAt [C] (genome j) p) :
    ∃ q, MatchAt [A, C, G] (genome j) q ∧ q ≤ p ∧ p + 1 ≤ q + 3 := by
  have positions : exactPositions [C] [A, C, G] = {1} := by decide
  have unique : ∃! a, MatchAt [C] [A, C, G] a := by
    simp only [← mem_exactPositions, positions, Finset.mem_singleton]
    exact ⟨1, rfl, fun _ h => h⟩
  exact (exactMapability_eq_iff_contained unique genome).mp (by decide) j p hc

-- No window may cross a string boundary or count a truncated final suffix.
private theorem endpoints : mapability [A, C] (fun b : Bool => if b then [C] else [A]) 0 = 0 ∧
    mapability [T, T, T] (fun _ : Unit => [A, C]) 3 = 0 ∧
    mapability ([] : List Base) genome 1 = 10 ∧ mapabilityMap [A] genome 2 1 = [] := by decide

-- AA in the one-string genome AA contains both occurrences of A. Containment alone therefore
-- cannot replace fixed-offset coverage without uniqueness inside the longer word.
private theorem repeated_offset_counterexample :
    exactPositions [A] [A, A] = {0, 1} ∧
    exactMapability [A, A] (fun _ : Unit => [A, A]) = 1 ∧
    exactMapability [A] (fun _ : Unit => [A, A]) = 2 ∧
    (∀ p, MatchAt [A] [A, A] p → ∃ q, MatchAt [A, A] [A, A] q ∧
      q ≤ p ∧ p + [A].length ≤ q + [A, A].length) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro p hp
  refine ⟨0, ⟨by decide, by simp⟩, Nat.zero_le _, ?_⟩
  have h := hp.2.length_le
  have hb := hp.1
  simp only [List.length_drop, List.length_cons, List.length_nil] at h hb ⊢
  omega

end Cslib.Bioinformatics.Assembly.KmerMapability
