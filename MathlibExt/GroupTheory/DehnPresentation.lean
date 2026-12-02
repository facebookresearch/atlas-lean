/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup

/-!
# Dehn presentations

A nonempty finite family of word pairs defines both shortening rules on raw signed words and
relators in the free group. The Dehn condition tests the rules on all nonempty words representing
`1` in the resulting presentation, including words that are not freely reduced.

## References

* Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester
  2022, version of July 29, 2022, Definition 6.4.4 and Example 6.4.5,
  https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf.
-/

@[expose] public section

namespace MetaMathlibExt

open PresentedGroup

variable {S ι : Type*}

local notation "rels(" u "," v ")" =>
  Set.range (fun j ↦ FreeGroup.mk (u j) * (FreeGroup.mk (v j))⁻¹)

/-- **Dehn presentation.** For a finite generator type `S` and finite index type `ι`, the family
of word pairs `(u j, v j)` is a Dehn presentation if `ι` is nonempty, every `v j` is strictly
shorter than `u j`, and every nonempty word `w` representing `1` in the presented group contains
some `u j` as a contiguous block. The letters `(s, true)` and `(s, false)` denote `s` and its
formal inverse. Length, nonemptiness and containment refer to the lists before free reduction;
only the relators `FreeGroup.mk (u j) * (FreeGroup.mk (v j))⁻¹` and the identity test use the free
group and its quotient. The family must be nonempty even if all its relators equal `1`.
See Löh, *Geometric Group Theory* (2022), Definition 6.4.4. -/
def IsDehnPresentation [Finite S] [Finite ι] (u v : ι → List (S × Bool)) : Prop :=
  Nonempty ι ∧ (∀ j, (v j).length < (u j).length) ∧
    ∀ w ≠ [],
      mk rels(u, v) (FreeGroup.mk w) = 1 →
        ∃ j l r, w = l ++ u j ++ r

/-- **Dehn presentation via words with no matching rule.** A finite word family on a finite
alphabet is a Dehn presentation exactly when it is nonempty, each rule strictly shortens, and each
nonempty raw word that contains none of the left sides represents a nonidentity element. -/
theorem isDehnPresentation_iff [Finite S] [Finite ι] {u v : ι → List (S × Bool)} :
    IsDehnPresentation u v ↔
      Nonempty ι ∧ (∀ j, (v j).length < (u j).length) ∧
        ∀ w ≠ [], (∀ j l r, w ≠ l ++ u j ++ r) →
          mk rels(u, v) (FreeGroup.mk w) ≠ 1 := by
  classical
  constructor
  · rintro ⟨hi, hl, hc⟩
    refine ⟨hi, hl, fun w hw hnone h1 ↦ ?_⟩
    obtain ⟨j, l, r, he⟩ := hc w hw h1
    exact hnone j l r he
  · rintro ⟨hi, hl, hc⟩
    refine ⟨hi, hl, fun w hw h1 ↦ ?_⟩
    by_contra! hnone
    exact hc w hw hnone h1

end MetaMathlibExt
