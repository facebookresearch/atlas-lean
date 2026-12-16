/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraphComponents
import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraphRelabeling
import Mathlib.Tactic.FinCases

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

private def rails : EdgeIndexedMultigraph (Fin 2) (Fin 2) where
  ends _ := s(0, 1)
  loopless := by
    intro _ v
    fin_cases v <;> decide

private def embed : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)

example : (rails.extendVertices embed).ends 0 = s(0, 1) ∧
    (rails.extendVertices embed).ends 1 = s(0, 1) := ⟨rfl, rfl⟩

example : (rails.extendVertices embed).degree 2 = 0 := by
  apply rails.extendVertices_degree_outside embed
  rintro ⟨v, hv⟩
  fin_cases v
  · exact (by decide : (0 : Fin 3) ≠ 2) hv
  · exact (by decide : (1 : Fin 3) ≠ 2) hv

private def components (_ : Bool) : EdgeIndexedMultigraph (Fin 2) (Fin 2) := rails

example : (sigmaUnion components).ends ⟨true, 0⟩ = s(⟨true, 0⟩, ⟨true, 1⟩) := rfl

example : ¬ (sigmaUnion components).Inc ⟨true, 0⟩ ⟨false, 0⟩ := by
  intro h
  exact (by decide : false ≠ true) (sigmaUnion_index_eq_of_inc components h)

private def swapNames : Relabeling rails rails where
  vertex := Equiv.swap 0 1
  edge := Equiv.swap 0 1
  ends_eq _ := by
    change s((0 : Fin 2), 1) = s(1, 0)
    rw [Sym2.eq_swap]

private def circuit : rails.IndexedWalk 0 0 :=
  .cons 0 rfl (.cons 1 (by change s((0 : Fin 2), 1) = s(1, 0); rw [Sym2.eq_swap]) (.nil 0))

example : (swapNames.walk circuit).support = [1, 0, 1] ∧
    (swapNames.walk circuit).edges = [1, 0] := ⟨rfl, rfl⟩

example : (swapNames.walk circuit).IsEulerian := by
  apply swapNames.walk_isEulerian
  rw [IndexedWalk.isEulerian_iff, IndexedWalk.isTrail_iff]
  change ([0, 1] : List (Fin 2)).Nodup ∧ ∀ e : Fin 2, e ∈ ([0, 1] : List (Fin 2))
  decide
