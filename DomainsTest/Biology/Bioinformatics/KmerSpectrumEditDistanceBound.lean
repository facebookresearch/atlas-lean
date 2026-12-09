/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.KmerSpectrumEditDistanceBound
import CSLibExt.Algorithms.Lean.DynamicProgramming.AlignmentBridges

/-!
# Tests for marker-gene centroid filtering

Use A, C, G, T = 0, 1, 2, 3. The query AC occurs inside GACT but not CA. At budget zero,
width one retains both, width two separates them, and exact fitting after either spectrum
test retains just GACT. The tests below also exercise overlapping occurrences and the sign
of the negative mass in the original finite-alphabet statements.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.KmerSpectrumEditDistanceBound

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Filtering.KmerSpectrumFilter
open Domains.Biology.Bioinformatics.KmerSpectrumEditDistanceBound

private def ac : List (Fin 4) := [0, 1]
private def centroid : Bool → List (Fin 4)
  | false => [2, 0, 1, 3]
  | true => [1, 0]

-- Three overlapping copies of AA, not merely one distinct word.
example : spectrum 2 ([0, 0, 0, 0] : List (Fin 4)) (fun _ => 0) = 3 := by decide
example : pos (spectrum 2 ([0, 0, 0, 0] : List (Fin 4))) = 3 := by decide

-- One substitution changes both overlapping 2-mers in each direction.
example :
    let x : List (Fin 4) := [0, 0, 0]
    let y : List (Fin 4) := [0, 1, 0]
    (editDistance x y).ret.distance = 1 ∧ pos (spectrum 2 x - spectrum 2 y) = 2 ∧
      neg (spectrum 2 x - spectrum 2 y) = -2 := by
  dsimp only
  refine ⟨?_, by decide⟩
  have h : ((editDistance ([0, 0, 0] : List (Fin 4)) [0, 1, 0]).ret.distance : ℤ) = 1 :=
    (editDistance_distance_eq_neg_nwScore _ _).trans (by decide)
  exact_mod_cast h

example : neg (spectrum 2 (centroid false) - spectrum 2 ac) = 0 :=
  neg_spectrum_sub_eq_zero_of_isInfix 2 ⟨[2], [3], rfl⟩

example : centroidFitDistance ac (centroid false) = 0 ∧
    centroidFitDistance ac (centroid true) = 1 := by decide

example : ¬∃ t, t <:+: centroid true ∧ (editDistance ac t).ret.distance ≤ 0 := by
  rw [← centroidFitDistance_le_iff]
  decide

-- Strict rejection matters: the deficit 2 exactly equals k * d for AAA versus ACA.
example :
    let q : List (Fin 4) := [0, 0, 0]
    let c : List (Fin 4) := [0, 1, 0]
    pos (spectrum 2 q - spectrum 2 c) = 2 * (centroidFitDistance q c : ℤ) := by decide

example : spectrumCandidates {1} 0 ac centroid Finset.univ = {false, true} := by decide
example : spectrumCandidates {1, 2} 0 ac centroid Finset.univ = {false} := by decide

example : (spectrumCandidates {1} 0 ac centroid Finset.univ).filter
    (fun i => centroidFitDistance ac (centroid i) ≤ 0) = {false} := by
  rw [filter_spectrumCandidates]
  decide

-- Budget one retains the inexact CA as well. A zero-width test must not reject a
-- one-letter query fitted to the empty centroid by one deletion.
example : spectrumCandidates {1, 2} 1 ac centroid Finset.univ = {false, true} := by decide
example : spectrumCandidates {0, 1} 1 [0] (fun _ : Unit => []) {()} = {()} := by decide

-- Neither centroid in this pool contains A. Their summed 1-mer spectra still cannot
-- account for both A occurrences in the query, even with an edit budget of one.
example : spectrumCandidates {1, 2} 1 [0, 0]
    (fun b : Bool => if b then [1] else [2]) Finset.univ = ∅ := by
  apply spectrumCandidates_eq_empty_of_pool_deficit (k := 1) <;> decide

end DomainsTest.Biology.Bioinformatics.KmerSpectrumEditDistanceBound
