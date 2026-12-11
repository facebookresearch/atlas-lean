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

-- Suppressing a vertex of a triangle creates a parallel edge, not a single simple edge.
private def triangle : Network (Fin 3) 3 :=
  ⟨{s(0, 1), s(1, 2), s(0, 2)}, id⟩

example : triangle.multiplicity 0 (.inr 1) (.inr 2) = 2 ∧
    triangle.multiplicity 0 (.inr 0) (.inr 1) = 0 := by decide

-- Below the five-label threshold, the different quartet resolutions 01|23 and 02|13
-- yield identical labelled deletion cards; no relabelling of the centers identifies them.
private def quartet (p : Fin 4 → Fin 2) : Network (Fin 4) 2 := ⟨{s(0, 1)}, p⟩

private def quartetA := quartet (fun x => if x = 0 ∨ x = 1 then 0 else 1)
private def quartetB := quartet (fun x => if x = 0 ∨ x = 2 then 0 else 1)

example : (∀ x, quartetA.CardAgrees quartetB x) ∧ ¬ quartetA.Isomorphic quartetB := by
  constructor
  · decide
  · rintro ⟨e, he⟩
    have hh : ∀ f : Fin 2 → Fin 2, ¬ (∀ u v, quartetA.links u v =
        quartetB.links (Sum.map id f u) (Sum.map id f v)) := by decide
    exact hh e he

end Phylogenetics.LeafDeck.Tests
