/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.SemiGlobalAlignment
public import CSLibExt.Bioinformatics.Filtering.KmerSpectrumFilter
import CSLibExt.Algorithms.Lean.DynamicProgramming.AlignmentBridges
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Word-based filtering of marker-gene cluster centroids

A query is matched against a substring of a centroid: unaligned flanks of the centroid are
free, but the entire query must be aligned. We use `Fin 4` for the DNA alphabet (A, C, G, T).
Centroids have labels, so even identical sequences may represent different candidates.

The imported `KmerSpectrumFilter` provides the finite-alphabet definitions `spectrum`, `pos`
and `neg`, the window count, both edit-distance inequalities, substring monotonicity in its
negative-mass form, and the semi-global bound and rejection rule (`semiGlobal_spectrum_bound`).
Here `centroidFitDistance` connects that substring formulation to the optimal fitting score.
`spectrumCandidates` tests several word lengths without computing any alignments. The exact
set of matching centroids is unchanged if this test is applied first; a deficit against a
pooled spectrum can also exclude all candidates at once.

Source: M. Ghodsi, B. Liu and M. Pop, *DNACLUST: accurate and efficient clustering of
phylogenetic marker genes*, BMC Bioinformatics 12 (2011), 271, “Word-based Filter”,
Observations 1–2 and Lemma 1. The fitting-score bridge and finite-set equalities are derived here.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace CSLibExt.Bioinformatics.KmerSpectrumEditDistanceBound

open Cslib.Algorithms.Lean
open Cslib.Bioinformatics.Filtering.KmerSpectrumFilter

/-- For DNA query `q` and centroid sequence `c`, take the natural part of the negated fitting
score of all of `q` against a contiguous substring of `c`, including the empty substring.
Matches score zero, mismatches and gaps score minus one, and the flanks of `c` are free.
Source: Ghodsi, Liu and Pop (2011), “Word-based Filter”, for the substring edit cost;
its expression using the Needleman–Wunsch fitting score is derived here. -/
def centroidFitDistance (q c : List (Fin 4)) : ℕ :=
  (-fittingScore (fun a b => if a == b then 0 else -1) (-1) q c).toNat

private theorem exists_minimizing_infix (q c : List (Fin 4)) :
    ∃ t, t <:+: c ∧ (editDistance q t).ret.distance = centroidFitDistance q c := by
  obtain ⟨t, ht, hscore⟩ := exists_nwScore_eq_fittingScore
    (fun a b => if a == b then 0 else -1) (-1) q c
  refine ⟨t, mem_infixes.mp ht, ?_⟩
  have h := editDistance_distance_eq_neg_nwScore q t
  rw [hscore] at h
  simpa [centroidFitDistance] using congrArg Int.toNat h

/-- For DNA sequences `q`, `c` and a natural edit budget `d`, the centroid fitting distance is
at most `d` exactly when some contiguous substring of `c` has unit-cost Levenshtein distance
at most `d` from `q`. Source: Ghodsi, Liu and Pop (2011), Lemma 1, for the substring criterion;
its equivalence with the threshold on the optimal fitting score is derived here. -/
theorem centroidFitDistance_le_iff (q c : List (Fin 4)) (d : ℕ) :
    centroidFitDistance q c ≤ d ↔ ∃ t, t <:+: c ∧ (editDistance q t).ret.distance ≤ d := by
  constructor
  · intro h
    obtain ⟨t, ht, heq⟩ := exists_minimizing_infix q c
    exact ⟨t, ht, heq.le.trans h⟩
  · rintro ⟨t, ht, h⟩
    have hs := nwScore_le_fittingScore (fun a b => if a == b then 0 else -1) (-1)
      (xs := q) (mem_infixes.mpr ht)
    have he := editDistance_distance_eq_neg_nwScore q t
    have hmin := Int.toNat_le_toNat (neg_le_neg hs)
    rw [← he] at hmin
    apply le_trans _ h
    simpa [centroidFitDistance] using hmin

/-- For a positive word length `k`, DNA query `q` and centroid `c`, the sum of the positive
entries of the query spectrum minus the centroid spectrum is at most `k` times their optimal
fitting distance. Source: Ghodsi, Liu and Pop (2011), Lemma 1, applied here to an attaining
substring to give the bound on the computed optimum. -/
theorem spectrumDeficit_le_centroidFitDistance {k : ℕ} (hk : 0 < k) (q c : List (Fin 4)) :
    pos (spectrum k q - spectrum k c) ≤ (k : ℤ) * centroidFitDistance q c := by
  obtain ⟨t, ht, heq⟩ := exists_minimizing_infix q c
  simpa only [heq] using pos_spectrum_sub_le_of_isInfix hk q ht

/-- Among a finite pool of centroid labels with DNA sequences `seq`, retain those for which,
for each positive `k` in the finite set `widths`, the positive mass of the query spectrum
minus the centroid spectrum is at most `k` times the natural edit budget `d`. Zero, if present,
is ignored. Source: Ghodsi, Liu and Pop (2011), “Word-based Filter”, for the single-width test;
the finite collection of tests on labeled centroids is the formulation used here. -/
def spectrumCandidates {ι : Type*} (widths : Finset ℕ) (d : ℕ) (q : List (Fin 4))
    (seq : ι → List (Fin 4)) (pool : Finset ι) : Finset ι :=
  pool.filter fun i => ∀ k ∈ widths, 0 < k → pos (spectrum k q - spectrum k (seq i)) ≤ (k : ℤ) * d

/-- Given a finite pool of labeled DNA centroids, query `q`, natural edit budget `d` and any
finite set of word lengths, selecting centroids within fitting distance `d` after the spectrum
filter gives exactly the same labels as selecting by fitting distance in the original pool.
Source: Ghodsi, Liu and Pop (2011), the filter following Lemma 1; the equality of the two
finite sets for multiple word lengths is derived here. -/
theorem filter_spectrumCandidates {ι : Type*} (widths : Finset ℕ) (d : ℕ) (q : List (Fin 4))
    (seq : ι → List (Fin 4)) (pool : Finset ι) :
    (spectrumCandidates widths d q seq pool).filter (fun i => centroidFitDistance q (seq i) ≤ d) =
      pool.filter (fun i => centroidFitDistance q (seq i) ≤ d) := by
  ext i
  simp only [spectrumCandidates, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hi, _⟩, hd⟩
    exact ⟨hi, hd⟩
  · rintro ⟨hi, hd⟩
    refine ⟨⟨hi, fun k _ hk => (spectrumDeficit_le_centroidFitDistance hk q (seq i)).trans ?_⟩, hd⟩
    exact_mod_cast Nat.mul_le_mul_left k hd

/-- Given a finite pool of labeled DNA centroids, query `q`, natural budget `d` and a positive
`k` among the chosen word lengths, suppose the positive mass of the query spectrum minus the
sum of all centroid spectra exceeds `k * d`. Then no label survives the spectrum filter.
Source: Ghodsi, Liu and Pop (2011), Lemma 1 and “Word-based Filter”, for the group-pruning idea
with summed spectra (where the paper fixes the centroid and pools unclustered sequences, whereas
the blueprint's summed-centroid bound pools candidate centroids on the opposite side); emptiness
of this multiple-width candidate set is derived here. -/
theorem spectrumCandidates_eq_empty_of_pool_deficit {ι : Type*} {widths : Finset ℕ} {k d : ℕ}
    {q : List (Fin 4)} (seq : ι → List (Fin 4)) (pool : Finset ι) (hw : k ∈ widths) (hk : 0 < k)
    (h : (k : ℤ) * d < pos (spectrum k q - ∑ j ∈ pool, spectrum k (seq j))) :
    spectrumCandidates widths d q seq pool = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hmem, hpass⟩ := Finset.mem_filter.mp hi
  have hle : pos (spectrum k q - ∑ j ∈ pool, spectrum k (seq j)) ≤
      pos (spectrum k q - spectrum k (seq i)) := by
    apply Finset.sum_le_sum
    intro w _
    apply max_le_max_right
    simp only [Pi.sub_apply, Finset.sum_apply]
    exact sub_le_sub_left (Finset.single_le_sum
      (f := fun j => spectrum k (seq j) w) (fun j _ => spectrum_nonneg k (seq j) w) hmem) _
  exact (not_lt_of_ge (hle.trans (hpass k hw hk))) h

end CSLibExt.Bioinformatics.KmerSpectrumEditDistanceBound
