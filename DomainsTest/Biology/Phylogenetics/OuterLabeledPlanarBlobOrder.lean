/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.OuterLabeledPlanarBlobOrder
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Lemmas

open Phylogenetics.BlobFrontier Set
open scoped unitInterval

-- The full square and its four geometric corners realize one order, but not an interlacing.
private theorem corners : HasSquareChart ((0, 0) : I × I) (1, 0) (1, 1) (0, 1) := by
  exact ⟨univ, (Homeomorph.Set.univ _).symm, fun _ ↦ ⟨trivial, trivial, trivial, trivial⟩,
    rfl, rfl, rfl, rfl⟩

example : ¬ HasSquareChart ((0, 0) : I × I) (1, 1) (0, 1) (1, 0) := corners.not_interlaced

private def squareLabel : Fin 3 → I × I := ![(1, 0), (1, 1), (0, 1)]

private theorem squareOrder (a b c : Fin 3) (hb : b ∈ uIoo a c) :
    HasSquareChart ((0, 0) : I × I) (squareLabel a) (squareLabel b) (squareLabel c) := by
  have flipped : HasSquareChart ((0, 0) : I × I) (0, 1) (1, 1) (1, 0) :=
    ⟨univ, (Homeomorph.prodComm I I).trans (Homeomorph.Set.univ _).symm,
      fun _ ↦ ⟨trivial, trivial, trivial, trivial⟩, rfl, rfl, rfl, rfl⟩
  simp only [uIoo_eq_union, mem_union, mem_Ioo] at hb
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact corners | exact flipped | exact False.elim (by revert hb; decide)

-- Moving a different vertex opposite the anchor is not a change of orientation.
example : ¬ ∀ a b c : Fin 3, Equiv.swap 0 1 b ∈ uIoo (Equiv.swap 0 1 a) (Equiv.swap 0 1 c) →
    HasSquareChart ((0, 0) : I × I) (squareLabel a) (squareLabel b) (squareLabel c) := by
  intro hs
  rcases ranks_eq_or_reverse_of_square_charts ((0, 0) : I × I) squareLabel (Equiv.refl _)
      (Equiv.swap 0 1) squareOrder hs with h | h
  · exact (by decide : Equiv.swap (0 : Fin 3) 1 0 ≠ 0) (Equiv.congr_fun h 0)
  · exact (by decide : Equiv.swap (0 : Fin 3) 1 0 ≠ Fin.rev 0) (Equiv.congr_fun h 0)

-- With just two labels besides the anchor there are no quartet constraints.
example (s : Equiv.Perm (Fin 2)) : s = Equiv.refl _ ∨ s = Fin.revPerm := by
  apply ranks_eq_or_reverse_of_square_charts (X := Unit) () (fun _ ↦ ()) (Equiv.refl _) s
  all_goals
    intro a b c h
    simp only [uIoo_eq_union, mem_union, mem_Ioo] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
