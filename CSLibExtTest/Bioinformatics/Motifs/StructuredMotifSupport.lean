/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.StructuredMotifSupport

/-!
# Checks for structured motif support

The EXMOTIF example bounds the weighted support of a suffix of an individual motif matching a
template. The gap products do not depend on which fixed-length component words instantiate it.
In particular the sharp integral consequences of the displayed ratio are ceilings, not floors.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Motifs.StructuredMotifSupport

open StructuredMotif

private def gt : StructuredMotif Char :=
  cons (.letter 'G') ⟨(1, 3), by decide⟩ (.single (.letter 'T'))

private def oneSeq (s : String) : Unit → List Char := fun _ => s.toList

-- At a nonzero offset the full word fits in the first text, but is truncated in the second.
open Cslib.Algorithms.Lean.StringMatching in
example : MatchAt [false, true] [true, false, true] 1 ∧
    ¬ MatchAt [false, true] [true, false] 1 := by
  simp only [← Component.matchesAt_exact_iff_matchAt [false, true] (by decide)]
  decide

-- A concrete motif accepts tuple literals without a type annotation on either coordinate.
example : occurrencesSeq (cons (.letter false) ⟨(0, 0), by decide⟩ (.single (.letter true)))
    [false, true] = {(0, 1)} := by decide

-- Check the actual tuples: three different placements of T, not three initial positions.
example : occurrencesSeq gt "GCTTT".toList = {(0, 2), (0, 3), (0, 4)} := by decide

example : weightedSupport gt (oneSeq "GCTTT") = 3 ∧
    weightedSupport (.single (.letter 'G')) (oneSeq "GCTTT") = 1 ∧
    weightedSupport (gt.suffix 1) (oneSeq "GCTTT") = 3 := by decide

example : weightedSupport gt (oneSeq "GCTTT") ≤ 3 * 3 :=
  weightedSupport_le_suffix_mul gt (oneSeq "GCTTT") 1

private def shortGap : NonemptyInterval ℕ := ⟨(3, 5), by decide⟩
private def longGap : NonemptyInterval ℕ := ⟨(0, 4), by decide⟩

-- A wildcard matches any full window but never a truncated one.
private def anyWord (n : ℕ) (hn : 0 < n) : Component Char := ⟨n, hn, fun _ _ => true⟩

private def two := anyWord 2 (by decide)
private def three := anyWord 3 (by decide)
private def template := cons two shortGap (cons three longGap (.single three))

example : gapSpan shortGap = 3 ∧ gapSpan longGap = 5 ∧ gapSpanProd template 1 = 3 ∧
    gapSpanProd template 2 = 15 := by decide

example {ι : Type*} [Fintype ι] (S : ι → List Char) (hq : 100 ≤ weightedSupport template S) :
    7 ≤ weightedSupport (.single three) S ∧ 34 ≤ weightedSupport (cons three longGap
      (.single three)) S :=
  ⟨quorum_ceil_le_suffix template S 2 hq, quorum_ceil_le_suffix template S 1 hq⟩

-- The template thresholds also hold separately for every choice of its matching words.
example {ι : Type*} [Fintype ι] (S : ι → List Char) (x y z : Component Char)
    (hq : 100 ≤ weightedSupport (cons x shortGap (cons y longGap (.single z))) S) :
    7 ≤ weightedSupport (.single z) S ∧ 34 ≤ weightedSupport (cons y longGap (.single z)) S := by
  let m := cons x shortGap (cons y longGap (.single z))
  have h₂ := quorum_ceil_le_suffix m S 2 hq
  have h₁ := quorum_ceil_le_suffix m S 1 hq
  have fac₂ : gapSpanProd m 2 = 15 := rfl
  have fac₁ : gapSpanProd m 1 = 3 := rfl
  rw [fac₂] at h₂
  rw [fac₁] at h₁
  exact ⟨h₂, h₁⟩

example : (100 + 15 - 1) / 15 = 7 ∧ 6 * 15 < 100 ∧
    (100 + 3 - 1) / 3 = 34 ∧ 33 * 3 < 100 := by decide

example {ι : Type*} [Fintype ι] (S : ι → List Char) (h : weightedSupport (.single three) S ≤ 6) :
    weightedSupport template S < 100 := by
  apply weightedSupport_lt_of_suffix_lt template S 2
  change weightedSupport (.single three) S * 15 < 100
  omega

-- A sharp bound with positive support, a proper suffix, and three permitted gap lengths.
private def sharp := cons (.letter 'G') ⟨(0, 2), by decide⟩ (.single (.letter 'T'))

example : occurrencesSeq sharp "GGGT".toList = {(0, 3), (1, 3), (2, 3)} ∧
    weightedSupport sharp (oneSeq "GGGT") = weightedSupport (sharp.suffix 1) (oneSeq "GGGT") *
      gapSpanProd sharp 1 := by decide

private def adjacent : NonemptyInterval ℕ := ⟨(0, 0), by decide⟩
private def nearAC := Component.substitutions ['A', 'C'] (by decide) 1
private def nearACT := cons nearAC adjacent (.single (.letter 'T'))

example : nearAC.matchesAt "AGT".toList 0 = true ∧ nearAC.matchesAt "GG".toList 0 = false ∧
    nearAC.matchesAt ['A'] 0 = false ∧ nearAC.matchesAt "AGT".toList 3 = false := by decide

example : weightedSupport nearACT (oneSeq "AGT") = 1 ∧
    weightedSupport (cons (.exact ['A', 'C'] (by decide)) adjacent (.single (.letter 'T')))
      (oneSeq "AGT") = 0 := by decide

example : weightedSupport nearACT (oneSeq "AGT") ≤ weightedSupport (nearACT.suffix 1)
    (oneSeq "AGT") * gapSpan adjacent := weightedSupport_le_suffix_mul nearACT (oneSeq "AGT") 1

private def twoSeq (i : Bool) := if i then "GCTTT".toList else "GAT".toList

example : sequenceSupport gt twoSeq = 2 ∧ weightedSupport gt twoSeq = 4 ∧
    (occurrences gt twoSeq).card = 4 := by decide

-- The T-only sequence gains support on restriction to the suffix, but not for the whole motif.
example : let S := fun b : Bool => if b then "GCTTT".toList else ['T']
    sequenceSupport gt S = 1 ∧ sequenceSupport (gt.suffix 1) S = 2 := by decide

example : gapSpan adjacent = 1 ∧ GapAllows adjacent 0 2 2 ∧ ¬ GapAllows adjacent 0 2 1 := by decide

example : let m := StructuredMotif.single (.letter 'T')
    m.suffix 0 = m ∧ gapSpanProd m 0 = 1 ∧ weightedSupport m (oneSeq "TT") = 2 :=
  ⟨rfl, rfl, by decide⟩

example : occurrencesSeq gt [] = ∅ ∧ weightedSupport gt (oneSeq "") = 0 ∧
    sequenceSupport gt (oneSeq "") = 0 := by decide

example (S : Fin 0 → List Char) : weightedSupport gt S = 0 ∧ sequenceSupport gt S = 0 := by
  simp [weightedSupport, sequenceSupport]

end Cslib.Bioinformatics.Motifs.StructuredMotifSupport
