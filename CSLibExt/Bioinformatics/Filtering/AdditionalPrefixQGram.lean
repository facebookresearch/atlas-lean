/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Filtering.QGramLemma

import Mathlib.Data.Finset.Powerset

/-!
# Additional-prefix `q`-gram filtering

A mismatch can spoil at most one member of a family of disjoint windows of a finite word.
With `k + 2` selected offsets and at most `k` mismatches, at least two offsets therefore
support the candidate. This is equivalent to intersecting the ordinary prefix filters for
all subfamilies of size `k + 1`.

## References

* J. Kim, C. Li and X. Xie, *Improving read mapping using additional prefix grams*,
  BMC Bioinformatics 15:42 (2014), Lemma 1 and the candidate generation section,
  <https://doi.org/10.1186/1471-2105-15-42>.
-/

namespace Cslib.Bioinformatics.Filtering.AdditionalPrefixQGram

open Finset QGramLemma

variable {α ι γ : Type*} {w q k : ℕ}

private theorem card_badOffsets_le_hammingDist [DecidableEq α] {x y : Fin w → α}
    (s : Finset (Fin (w + 1 - q)))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (i : ℕ) + q ≤ j ∨ (j : ℕ) + q ≤ i) :
    (s.filter fun i => qGram x q i ≠ qGram y q i).card ≤ hammingDist x y := by
  let bad := s.filter fun i => qGram x q i ≠ qGram y q i
  let mismatches : Finset (Fin w) := univ.filter fun j => x j ≠ y j
  have mismatch (i : bad) :
      ∃ j : Fin w, j ∈ mismatches ∧ (i.val : ℕ) ≤ j ∧ (j : ℕ) < (i.val : ℕ) + q := by
    have hi := (mem_filter.mp i.property).2
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    rw [qGram_apply, qGram_apply] at hj
    refine ⟨⟨(i.val : ℕ) + (j : ℕ), by have := i.val.isLt; have := j.isLt; omega⟩, ?_, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, hj⟩
    · exact Nat.le_add_right _ _
    · exact Nat.add_lt_add_left j.isLt _
  let pos (i : bad) : mismatches :=
    ⟨Classical.choose (mismatch i), (Classical.choose_spec (mismatch i)).1⟩
  have hinj : Function.Injective pos := by
    intro i j heq
    apply Subtype.ext
    by_contra hij
    have hi := (Classical.choose_spec (mismatch i)).2
    have hj := (Classical.choose_spec (mismatch j)).2
    have he : ((Classical.choose (mismatch i) : Fin w) : ℕ) =
        ((Classical.choose (mismatch j) : Fin w) : ℕ) :=
      congrArg (fun p : mismatches => (p.val : ℕ)) heq
    have hiS := (mem_filter.mp i.property).1
    have hjS := (mem_filter.mp j.property).1
    rcases hd i.val hiS j.val hjS hij with h | h <;> omega
  exact card_le_card_of_injective hinj

private theorem two_hits_iff_every_prefix {s : Finset ι}
    (hs : s.card = k + 2) (p : ι → Prop) :
    (∀ t ∈ s.powersetCard (k + 1), ∃ i ∈ t, p i) ↔
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ p i ∧ p j := by
  classical
  constructor
  · intro h
    have herase (i : ι) (hi : i ∈ s) : s.erase i ∈ s.powersetCard (k + 1) := by
      refine mem_powersetCard.mpr ⟨erase_subset _ _, ?_⟩
      have := card_erase_add_one hi
      omega
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨i, hi, hpi⟩ := h _ (herase x hx)
    have hiS := mem_of_mem_erase hi
    obtain ⟨j, hj, hpj⟩ := h _ (herase i hiS)
    exact ⟨i, hiS, j, mem_of_mem_erase hj, (mem_erase.mp hj).1.symm, hpi, hpj⟩
  · rintro ⟨i, hi, j, hj, hij, hpi, hpj⟩ t ht
    obtain ⟨hts, htc⟩ := mem_powersetCard.mp ht
    by_cases hi' : i ∈ t
    · exact ⟨i, hi', hpi⟩
    by_cases hj' : j ∈ t
    · exact ⟨j, hj', hpj⟩
    have htwo : 1 < (s \ t).card :=
      one_lt_card.mpr ⟨i, mem_sdiff.mpr ⟨hi, hi'⟩, j, mem_sdiff.mpr ⟨hj, hj'⟩, hij⟩
    have := card_sdiff_of_subset hts
    omega

/-- **The two-of-`(k + 2)` non-overlapping `q`-gram filter.** Let `s` be `k + 2` pairwise
non-overlapping windows of width `q` in a word `x`. At a candidate position `p`, let `window p`
be the aligned word of the same length. The normalized occurrence list `L i` contains `p`
exactly when the `q`-grams at offset `i` agree. Then the intersection of the ordinary prefix
filters for all `k + 1` element subfamilies is the union of the pairwise intersections of the
lists. The latter contains every candidate within Hamming distance `k` and is contained in
the ordinary prefix filter of each such subfamily. -/
public theorem two_of_additional_prefix_qgram [DecidableEq α] (x : Fin w → α)
    (window : γ → Fin w → α) (s : Finset (Fin (w + 1 - q))) (L : Fin (w + 1 - q) → Set γ)
    (hs : s.card = k + 2)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (i : ℕ) + q ≤ j ∨ (j : ℕ) + q ≤ i)
    (hL : ∀ i ∈ s, ∀ p, p ∈ L i ↔ qGram x q i = qGram (window p) q i) :
    let prefixCandidates (t : Finset (Fin (w + 1 - q))) : Set γ := {p | ∃ i ∈ t, p ∈ L i}
    let pairwise : Set γ := {p | ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ p ∈ L i ∧ p ∈ L j}
    {p | ∀ t ∈ s.powersetCard (k + 1), p ∈ prefixCandidates t} = pairwise ∧
      {p | hammingDist x (window p) ≤ k} ⊆ pairwise ∧
      ∀ t ∈ s.powersetCard (k + 1), pairwise ⊆ prefixCandidates t := by
  refine ⟨?_, ?_, ?_⟩
  · ext p
    exact two_hits_iff_every_prefix hs (fun i => p ∈ L i)
  · intro p hp
    have hdist : hammingDist x (window p) ≤ k := hp
    have hb := card_badOffsets_le_hammingDist (x := x) (y := window p) s hd
    have hsplit :
        (s.filter fun i => qGram x q i = qGram (window p) q i).card +
          (s.filter fun i => qGram x q i ≠ qGram (window p) q i).card = s.card :=
      card_filter_add_card_filter_not (s := s) (fun i => qGram x q i = qGram (window p) q i)
    have htwo : 1 < (s.filter fun i => qGram x q i = qGram (window p) q i).card := by omega
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp htwo
    obtain ⟨hiS, hiEq⟩ := mem_filter.mp hi
    obtain ⟨hjS, hjEq⟩ := mem_filter.mp hj
    exact ⟨i, hiS, j, hjS, hij, (hL i hiS p).mpr hiEq, (hL j hjS p).mpr hjEq⟩
  · intro t ht p hp
    exact (two_hits_iff_every_prefix hs (fun i => p ∈ L i)).mpr hp t ht

end Cslib.Bioinformatics.Filtering.AdditionalPrefixQGram
