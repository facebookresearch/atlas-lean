/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Free.Gray.SupportedCriticalRegions

/-!
# Full supported occurrence-path coherence from actual source regions

The canonical sorting path crosses only different original strands.
Both orientations of an actual supported crossing normalize using the
genuine supported decreasing regions and actual inverse cancellation.
Whole source paths then normalize to the same supported sorted path.

This theorem is about literal original occurrence paths and their
supported source relation. The actual original Gray interpretation and
coverage identification are separate remaining proofs.
-/

@[expose] public section

namespace CategoryTheory.Gurski.FreeGray.SupportedCrossingWords

open CrossingWordReduction CrossingCriticalPairs CrossingPathCoherence

private def castDownPath {l m n : List Nat} (h : m = n) (p : DownPath l m) : DownPath l n := by
  cases h
  exact p

private theorem castDownPath_toPath {l m n : List Nat} (h : m = n) (p : DownPath l m) :
    (castDownPath h p).toPath = castPath h p.toPath := by
  cases h
  rfl

private theorem castPath_comp {l m n k : List Nat} (h : n = k)
    (p : CrossingPaths.Path l m) (q : CrossingPaths.Path m n) :
    castPath h (p.comp q) = p.comp (castPath h q) := by
  cases h
  rfl

private theorem castPath_castPath {l m n k : List Nat} (h₁ : m = n) (h₂ : n = k)
    (p : CrossingPaths.Path l m) :
    castPath h₂ (castPath h₁ p) = castPath (h₁.trans h₂) p := by
  cases h₁
  cases h₂
  rfl

private theorem castPath_inverse {l m n : List Nat} (h : m = n) (p : CrossingPaths.Path l m) :
    castPath h.symm (castPath h p) = p := by
  cases h
  rfl

private theorem Rel.castPath (strand : Strand) {l m n : List Nat} (h : m = n)
    {p q : CrossingPaths.Path l m} (r : Rel strand p q) :
    Rel strand (CrossingPathCoherence.castPath h p) (CrossingPathCoherence.castPath h q) := by
  cases h
  exact r

private theorem Rel.of_castPath (strand : Strand) {l m n : List Nat} (h : m = n)
    {p q : CrossingPaths.Path l m}
    (r : Rel strand (CrossingPathCoherence.castPath h p)
      (CrossingPathCoherence.castPath h q)) : Rel strand p q := by
  cases h
  exact r

/-- Actual decreasing supported source steps normalize by the same fixed-strand critical regions. -/
theorem decreasing_supported_normalizes (strand : Strand) {l m : List Nat} (s : Swap l m)
    (hs : Decreases s) (hl : Ordered strand l) :
    Rel strand (normalizeStep s hs) (sortingPath l).toPath := by
  have r := DownPath.supported_sorted_coherence strand
    (castDownPath (sortedWord_downPath (.cons s hs (.nil m))).symm
      (.cons s hs (sortingPath m)))
    (sortingPath l) hl (sortedWord_sorted l)
  simpa only [castDownPath_toPath, DownPath.toPath, normalizeStep,
    CrossingPaths.single, CrossingPaths.Path.comp] using r

/-- Both source orientations of a real supported crossing normalize by supported critical regions and its actual
inverse cap. -/
theorem swap_supported_normalizes (strand : Strand) {l m : List Nat} (s : Swap l m)
    (hc : Supported strand s.crossing) (hl : Ordered strand l) :
    Rel strand
      (castPath (sortedWord_swap s).symm ((CrossingPaths.single s.crossing).comp (sortingPath m).toPath))
      (sortingPath l).toPath := by
  cases swap_orientation s with
  | inl hs => exact decreasing_supported_normalizes strand s hs hl
  | inr hs =>
    let hword := sortedWord_swap s
    have hm := hc.ordered hl
    have h := decreasing_supported_normalizes strand s.reverse hs hm
    change Rel strand
      (castPath hword ((CrossingPaths.single s.reverse.crossing).comp
        (sortingPath l).toPath)) (sortingPath m).toPath at h
    have hk := Rel.castPath strand hword.symm
      (Rel.comp_right (CrossingPaths.single s.crossing) h)
    rw [← castPath_comp hword (CrossingPaths.single s.crossing)
          ((CrossingPaths.single s.reverse.crossing).comp (sortingPath l).toPath),
      castPath_inverse, Swap.reverse_crossing, ← CrossingPaths.Path.comp_assoc] at hk
    have hi := Rel.comp_left (sortingPath l).toPath (Rel.inverse (strand := strand) s.crossing hc)
    exact .trans (.symm hk) hi

/-- Every complete supported original occurrence path normalizes through genuine supported regions. -/
theorem supported_path_normalizes (strand : Strand) {l m : List Nat} (p : CrossingPaths.Path l m)
    (hp : SupportedPath strand p) (hl : Ordered strand l) :
    Rel strand (castPath (path_sortedWord p).symm (p.comp (sortingPath m).toPath))
      (sortingPath l).toPath := by
  induction hp with
  | nil => exact .refl _
  | @cons l k m c p hc hp ih =>
    let h₁ := sortedWord_swap (toSwap c)
    let h₂ := path_sortedWord p
    have ht := ih (hc.ordered hl)
    have hk := Rel.castPath strand h₁.symm
      (Rel.comp_right (CrossingPaths.single c) ht)
    rw [← castPath_comp h₂.symm (CrossingPaths.single c)
          (p.comp (sortingPath m).toPath), castPath_castPath] at hk
    have hs := swap_supported_normalizes strand (toSwap c)
      (by simpa only [toSwap_crossing] using hc) hl
    rw [toSwap_crossing] at hs
    simpa only [CrossingPaths.single, CrossingPaths.Path.comp] using Rel.trans hk hs

/-- Complete supported source paths cancel against their actual reverse using only supported elementary inverse
regions. -/
theorem supported_path_inverse (strand : Strand) {l m : List Nat} (p : CrossingPaths.Path l m)
    (hp : SupportedPath strand p) : Rel strand (p.comp p.reverse) (.nil l) := by
  induction hp with
  | nil => exact .refl _
  | cons c p hc hp ih =>
    change Rel strand
      ((CrossingPaths.single c).comp (p.comp (p.reverse.comp (CrossingPaths.single c.reverse)))) (.nil _)
    rw [← CrossingPaths.Path.comp_assoc p p.reverse (CrossingPaths.single c.reverse)]
    exact .trans (.comp_right (CrossingPaths.single c) (.comp_left (CrossingPaths.single c.reverse) ih))
      (Rel.inverse (strand := strand) c hc)

/-- Every two actual supported parallel occurrence paths differ only by genuine different-strand
inverse/distant/three-strand regions. -/
theorem supported_paths_coherent (strand : Strand) {l m : List Nat} (p q : CrossingPaths.Path l m)
    (hp : SupportedPath strand p) (hq : SupportedPath strand q) (hl : Ordered strand l) :
    Rel strand p q := by
  have h := Rel.of_castPath strand
    (p := p.comp (sortingPath m).toPath) (q := q.comp (sortingPath m).toPath)
    (path_sortedWord p).symm
    (Rel.trans (supported_path_normalizes strand p hp hl)
      (Rel.symm (supported_path_normalizes strand q hq hl)))
  have hc := Rel.comp_left (sortingPath m).toPath.reverse h
  rw [CrossingPaths.Path.comp_assoc, CrossingPaths.Path.comp_assoc] at hc
  have hm := hp.ordered hl
  have hi := supported_path_inverse strand (sortingPath m).toPath (sortingPath_supported strand m hm)
  have hleft := Rel.comp_right p hi
  have hright := Rel.comp_right q hi
  rw [CrossingPaths.Path.comp_nil] at hleft hright
  exact .trans (.symm hleft) (.trans hc hright)

end CategoryTheory.Gurski.FreeGray.SupportedCrossingWords

#print axioms CategoryTheory.Gurski.FreeGray.SupportedCrossingWords.swap_supported_normalizes
#print axioms CategoryTheory.Gurski.FreeGray.SupportedCrossingWords.supported_paths_coherent
