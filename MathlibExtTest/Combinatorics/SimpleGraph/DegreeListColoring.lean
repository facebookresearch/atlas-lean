/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DegreeListColoring
import Mathlib.Tactic.FinCases

namespace DegreeListColoringTest
open SimpleGraph SimpleGraph.DegreeList

-- Triangles 012 and 034 share only 0. Each triangle contributes its own two colors.
private def bow : SimpleGraph (Fin 5) where
  Adj x y := x ≠ y ∧ (x = 0 ∨ y = 0 ∨ (x.val ≤ 2 ↔ y.val ≤ 2))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
private instance : DecidableRel bow.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
private def lists (v : Fin 5) : Finset (Fin 4) :=
  if v = 0 then Finset.univ else if v.val ≤ 2 then {0, 1} else {2, 3}
example : ∀ v, (lists v).card = bow.degree v := by decide +kernel
private theorem bad : ¬∃ f : bow.Coloring (Fin 4), ∀ v, f v ∈ lists v := by
  have no : ¬∃ f : Fin 5 → Fin 4, (∀ v, f v ∈ lists v) ∧
      ∀ u v, bow.Adj u v → f u ≠ f v := by decide +kernel
  rintro ⟨f, ok⟩; exact no ⟨f, ok, fun _ _ e => f.valid e⟩
example : Gallai bow := by
  by_contra h
  have c := (choosable_iff (G := bow) (by decide +kernel)).mpr h
  exact bad (c (Fin 4) lists (by decide +kernel))

-- A square survives each one-vertex deletion as a connected path. Its whole vertex set is
-- neither complete nor isomorphic to any odd cycle, so *every* degree list colors it.
private abbrev square := cycleGraph 4
private abbrev U := (Finset.univ : Finset (Fin 4))
private theorem piece : Piece square U := by
  refine ⟨Finset.univ_nonempty, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
private theorem good : ¬Brick square U := by
  rintro (full | ⟨n, odd, ⟨e⟩⟩)
  · have ne : (⟨0, by simp⟩ : ↥U) ≠ ⟨2, by simp⟩ := by decide
    have m : (square.induce (U : Set (Fin 4))).Adj ⟨0, by simp⟩ ⟨2, by simp⟩ := full ▸ ne
    exact (by decide : ¬square.Adj 0 2) m
  · have card := Fintype.card_congr e.toEquiv
    have four : Fintype.card ↥(U : Set (Fin 4)) = 4 := by decide
    rw [four, Fintype.card_fin] at card; obtain ⟨k, hk⟩ := odd; omega
example : Choosable square := by
  intro C _ L size
  exact color_of_piece connected_cycleGraph_add_one piece good L size

end DegreeListColoringTest
