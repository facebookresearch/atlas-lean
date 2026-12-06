/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.DehnPresentation

@[expose] public section

namespace MathlibExt.GroupTheory.DehnPresentationWanted

/-- **Dehn presentation.** For finite generator and index types `S` and `ι`, an arbitrary family
of word pairs `(u j, v j)` is a Dehn presentation exactly when the family is nonempty, every
right side is strictly shorter than its left side, and every nonempty word representing the
identity in the group presented by the relators `u j * (v j)⁻¹` contains some `u j` contiguously.
The letters `(s, true)` and `(s, false)` denote a generator and its formal inverse. Length,
nonemptiness, and containment concern raw lists before free reduction; the relators and identity
test use the free group and its quotient by the normal closure of the relators.

Source: Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer
semester 2022 (version of July 29, 2022), Definition 6.4.4,
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
theorem_wanted isDehnPresentation_iff {S ι : Type*} [Finite S] [Finite ι]
    (u v : ι → List (S × Bool)) :
    MetaMathlibExt.IsDehnPresentation u v ↔
      Nonempty ι ∧ (∀ j, (v j).length < (u j).length) ∧
        ∀ (w : List (S × Bool)), w ≠ [] →
          PresentedGroup.mk
            (Set.range (fun j ↦ FreeGroup.mk (u j) * (FreeGroup.mk (v j))⁻¹))
            (FreeGroup.mk w) = 1 →
              ∃ (j : ι) (l r : List (S × Bool)), w = l ++ u j ++ r

end MathlibExt.GroupTheory.DehnPresentationWanted
