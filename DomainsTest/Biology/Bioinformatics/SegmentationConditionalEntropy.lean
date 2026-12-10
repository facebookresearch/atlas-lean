/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.SegmentationConditionalEntropy

/-!
# Cutting the same DNA word in two ways

Cut `ACGT` as `A | CG | T` and as `AC | GT`. Their union cuts at every base. The
conditional entropies are one bit and half a bit, respectively. A separate family
checks that many missing boundaries need not contribute much entropy distance.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.SegmentationConditionalEntropy

open Domains.Biology.Bioinformatics.SegmentationConditionalEntropy
open Composition Composition.Segmentation Cslib.Algorithms.Lean.SegmentationEntropy

private abbrev dna : List (Fin 4) := [0, 1, 2, 3]

private def p : Segmentation dna := ⟨[[0], [1, 2], [3]], by simp, rfl⟩
private def q : Segmentation dna := ⟨[[0, 1], [2, 3]], by simp, rfl⟩

-- The middle fragment CG meets both fragments of q; the fragment A misses GT.
example : overlapLength p q ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 ∧
    overlapLength p q ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 ∧
    overlapLength p q ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by decide +kernel

example : (scan p.layout q.layout).ret = [1, 2, 3, 4] ∧
    (scan p.layout q.layout).time = (4, 5) := by decide +kernel

private theorem unionCuts : (ones dna.length).boundaries = p.layout.boundaries ∪
    q.layout.boundaries := by decide +kernel

private theorem lossP : distance p.layout (ones dna.length) = 1 / 2 := by
  rw [distance_to_singleBases p]
  norm_num [p, dna, Real.logb, (Real.log_pos one_lt_two).ne']

private theorem lossQ : distance q.layout (ones dna.length) = 1 := by
  rw [distance_to_singleBases q]
  norm_num [q, dna, Real.logb, (Real.log_pos one_lt_two).ne']

private theorem directions : conditional p.layout q.layout = 1 ∧
    conditional q.layout p.layout = 1 / 2 := by
  obtain ⟨hpq, hqp, _⟩ := unionFormula p q (ones dna.length) unionCuts
  have hp := lossP
  have hq := lossQ
  rw [distance, (conditional_ones p.layout).1, (conditional_ones p.layout).2, zero_add] at hp
  rw [distance, (conditional_ones q.layout).1, (conditional_ones q.layout).2, zero_add] at hq
  rw [entropy_ones] at hpq hqp
  exact ⟨hpq.trans hq, hqp.trans hp⟩

example : (evaluate p.layout q.layout).ret = (1, 1 / 2) ∧ distance p.layout q.layout = 3 / 2 := by
  rw [(boundaryMerge p q).1, distance, directions.1, directions.2]
  norm_num

-- A single nucleotide is both the whole word and a singleton interval.
example : let a : Segmentation [0] := ⟨[[0]], by simp, rfl⟩
    conditional a.layout (ones 1) = 0 ∧ conditional (single 1 (by decide)) a.layout = 0 := by
  intro a
  exact ⟨(extremeComparisons a).2.1, (extremeComparisons a).1.2⟩

private def tracts (k r : ℕ) : List (List (Fin 4)) :=
  List.replicate k [0, 1] ++ List.replicate r [2]

private def paired (k r : ℕ) : Segmentation (tracts k r).flatten :=
  ⟨tracts k r, by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · have := (List.mem_replicate.mp h).2
      simp [this]
    · have := (List.mem_replicate.mp h).2
      simp [this], rfl⟩

private theorem tracts_length (k r : ℕ) : (tracts k r).flatten.length = k * 2 + r := by
  simp [tracts, List.length_flatten]

private theorem paired_length (k r : ℕ) : (paired k r).layout.length = k + r := by
  simp [paired, Segmentation.layout, Composition.length, tracts]

private theorem paired_distance (k r : ℕ) [NeZero (tracts k r).flatten.length] :
    distance (paired k r).layout (ones (tracts k r).flatten.length) =
      (k : ℝ) * 2 / (k * 2 + r) := by
  rw [distance_to_singleBases, tracts_length]
  simp [paired, tracts, Real.logb, (Real.log_pos one_lt_two).ne']

private instance : NeZero (tracts 16 2016).flatten.length := ⟨by rw [tracts_length]; decide⟩

-- Sixteen cuts disappear when sixteen two-base fragments are left unsplit.
-- On this 2048-base word their total cost is just 1/64 bit.
example : (tracts 16 2016).flatten.length - (paired 16 2016).layout.length = 16 ∧
    distance (paired 16 2016).layout (ones (tracts 16 2016).flatten.length) = 1 / 64 := by
  constructor
  · rw [paired_length, tracts_length]
  · rw [paired_distance]
    norm_num

end DomainsTest.Biology.Bioinformatics.SegmentationConditionalEntropy
