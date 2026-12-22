/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DisconnectedReconstruction

open SimpleGraph SimpleGraph.VertexDeck Finset

-- A three-vertex path and an isolate. Deleting its middle vertex gives three isolates,
-- deleting either end gives an edge and an isolate, and deleting the isolate gives the path.
private abbrev pathIso : SimpleGraph (Fin 4) := fromRel fun a b => a = 1 ∧ (b = 0 ∨ b = 2)
private instance : DecidableRel pathIso.Adj := fun a b => inferInstanceAs
  (Decidable (a ≠ b ∧ ((a = 1 ∧ (b = 0 ∨ b = 2)) ∨ (b = 1 ∧ (a = 0 ∨ a = 2)))))
private abbrev path3 : SimpleGraph (Fin 3) := fromRel fun a _ => a = 1
private instance : DecidableRel path3.Adj := fun a b => inferInstanceAs
  (Decidable (a ≠ b ∧ (a = 1 ∨ b = 1)))
private abbrev edgeIso : SimpleGraph (Fin 3) := fromRel fun a b => a = 0 ∧ b = 2
private instance : DecidableRel edgeIso.Adj := fun a b => inferInstanceAs
  (Decidable (a ≠ b ∧ ((a = 0 ∧ b = 2) ∨ (b = 0 ∧ a = 2))))
private abbrev edgeType := shape (⊤ : SimpleGraph (Fin 2))
private abbrev pointType := shape (⊥ : SimpleGraph (Fin 1))
private abbrev emptyType := shape (⊥ : SimpleGraph (Fin 0))
example : deck pathIso =
    {shape (⊥ : SimpleGraph (Fin 3)), shape edgeIso, shape edgeIso, shape path3} := by
  decide +kernel
example : (deck pathIso).count (shape edgeIso) = 2 ∧ fromCards (deck pathIso) edgeType = 2 := by
  constructor
  · decide +kernel
  · rw [fromCards_eq _ _ (by decide)]; decide +kernel
example : occurrences pathIso univ emptyType = 1 ∧ occurrences pathIso univ pointType = 4 := by
  decide +kernel
-- The host has two edges but no component of type K₂, and four singleton copies but just
-- one singleton component. This is where subtracting the larger path's contribution matters.
example : multiplicity (deck pathIso) edgeType = 0 ∧ multiplicity (deck pathIso) pointType = 1 ∧
    multiplicity (deck pathIso) (shape path3) = 1 := by
  have nc : ¬pathIso.Connected := by decide +kernel
  simp only [multiplicity_eq _ nc]; decide +kernel
-- For the smaller edge-plus-isolate example, run the decoder itself on a hand-built deck.
example : multiplicity {edgeType, shape (⊥ : SimpleGraph (Fin 2)), shape (⊥ : SimpleGraph (Fin 2))}
    edgeType = 1 := by decide +kernel
-- Deleting the middle vertex removes both edges. Deleting the isolate removes neither.
example :
    fromCards (deck pathIso) edgeType - incidence (shape (⊥ : SimpleGraph (Fin 3))) edgeType = 2 ∧
    fromCards (deck pathIso) edgeType - incidence (shape path3) edgeType = 0 := by
  rw [fromCards_eq _ _ (by decide)]; decide +kernel
-- Sharp order threshold: two isolates and a single edge have identical decks but are not
-- isomorphic. A singleton-card *set* would also discard one of the two copies.
example : deck (⊥ : SimpleGraph (Fin 2)) = deck (⊤ : SimpleGraph (Fin 2)) ∧
    ¬Nonempty ((⊥ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) := by
  constructor
  · decide +kernel
  · rw [← shape_eq_iff]; decide +kernel
example {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (d : deck pathIso = deck H) : Nonempty (pathIso ≃g H) :=
  disconnected (by decide) (by decide +kernel) d

-- The same public count can be used by density clients without recounting embeddings.
example : MathlibExt.Combinatorics.SimpleGraph.InducedDensity.inducedCountIn
    (⊤ : SimpleGraph (Fin 2)) pathIso univ = 2 := by
  rw [← occurrences_eq_inducedCountIn]; decide +kernel

-- Extra edges of the host matter for induced copies, but not for ordinary copies.
example : occurrences (⊤ : SimpleGraph (Fin 3)) univ (shape path3) = 0 ∧
    0 < subgraphCopies (⊤ : SimpleGraph (Fin 3)) univ path3 := by
  constructor
  · decide +kernel
  · classical
    let S := (univ : Finset (Fin 3))
    let e : ↥S ≃ Fin 3 := Equiv.ofBijective Subtype.val
      ⟨Subtype.val_injective, fun x => ⟨⟨x, mem_univ _⟩, rfl⟩⟩
    let J := path3.comap e
    have pos : 0 < Nat.card {K : SimpleGraph S //
        K ≤ (⊤ : SimpleGraph (Fin 3)).induce (S : Set _) ∧ Nonempty (path3 ≃g K)} := by
      apply Nat.card_pos_iff.mpr
      refine ⟨⟨⟨J, ?_, ⟨(SimpleGraph.Iso.comap e path3).symm⟩⟩⟩, inferInstance⟩
      intro u v adj; exact Subtype.val_injective.ne adj.ne
    apply lt_of_lt_of_le pos
    apply single_le_sum (f := fun S : Finset (Fin 3) => Nat.card {K : SimpleGraph S //
      K ≤ (⊤ : SimpleGraph (Fin 3)).induce (S : Set _) ∧ Nonempty (path3 ≃g K)})
      (fun _ _ => Nat.zero_le _)
    exact mem_powersetCard.mpr ⟨Subset.rfl, card_univ⟩
