/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.LeafReconstructibilityNetworks

/-! # Examples distinguishing fixed and unrestricted vertex counts -/

@[expose] public section

open Phylogenetics.LeafDeck Phylogenetics.LeafDeck.Network
open scoped Sym2

namespace Phylogenetics.LeafDeck.Tests

private def doubleStar : Network (Fin 5) 2 :=
  ⟨{s(0, 1)}, fun x => if x = 0 ∨ x = 1 then 0 else 1⟩

-- The ambiguous pair: deleting either cherry leaf gives the four-leaf star. Deleting a leaf
-- on the other side leaves two internal vertices, not one.
example : doubleStar.CardAgrees fiveStar 0 ∧ doubleStar.CardAgrees fiveStar 1 ∧
    ¬ doubleStar.CardAgrees fiveStar 2 := by
  decide

-- No renaming of the internal vertices makes the competing seven-vertex tree the star.
example : ¬ doubleStar.Isomorphic fiveStar := by
  rintro ⟨e, -⟩
  have := Fintype.card_congr e
  simp at this

-- A five-leaf star is not binary, whereas a quartet with two leaves at each center is.
example : ¬ fiveStar.IsBinary ∧
    (⟨{s(0, 1)}, fun x => if x < 2 then 0 else 1⟩ : Network (Fin 4) 2).IsBinary := by
  unfold IsBinary
  decide

end Phylogenetics.LeafDeck.Tests
