/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Nucleolus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.Nucleolus MathlibExt.GameTheory.ShapleyValue

-- Neither the empty coalition nor the grand coalition contributes to the profile.
example : properCoalitions (Player := Fin 1) = ∅ := by decide
example : properCoalitions (Player := Fin 2) = {{0}, {1}} := by decide

private def zeroOne : CoopGame (Fin 1) := ⟨fun _ => 0, rfl⟩

private theorem onePlayerProfile (x : Fin 1 → ℝ) : excessProfile zeroOne x = [] := by
  have h : (properCoalitions (Player := Fin 1)).card = 0 := by decide
  exact List.length_eq_zero_iff.mp ((length_excessProfile zeroOne x).trans h)

-- The single player must receive the grand worth even though the profile is empty.
example : (fun _ => 0) ∈ prenucleolus zeroOne := by
  refine ⟨?_, ?_⟩
  · simp [preimputations, zeroOne]
  · intro y _
    rw [onePlayerProfile, onePlayerProfile]

example : (fun _ => 0) ∈ nucleolus zeroOne := by
  refine ⟨?_, ?_⟩
  · simp [imputations, preimputations, zeroOne]
  · intro y _
    rw [onePlayerProfile, onePlayerProfile]

example : (fun _ => 1) ∉ prenucleolus zeroOne := by
  intro h
  have hc := prenucleolus_subset_preimputations zeroOne h
  norm_num [preimputations, zeroOne, Fin.sum_univ_one] at hc

private noncomputable def incompatible : CoopGame (Fin 2) := by
  classical
  exact ⟨fun S => if S = ∅ ∨ S = Set.univ then 0 else 1, by simp⟩

-- An efficient payoff need not be individually rational.
example : (fun _ => 0) ∈ preimputations incompatible := by
  classical
  simp [preimputations, incompatible]

example : (fun _ => 0) ∉ imputations incompatible := by
  classical
  intro h
  have notEmpty : ({0} : Set (Fin 2)) ≠ ∅ := by simp
  have notGrand : ({0} : Set (Fin 2)) ≠ Set.univ := by
    intro hS
    have hm : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hS ▸ Set.mem_univ _
    simp at hm
  have hs := h.2 (0 : Fin 2)
  norm_num [incompatible, notEmpty, notGrand] at hs

-- Repeated excesses occupy separate entries; they are not collapsed into a set.
example : (excessProfile incompatible (fun _ => 0)).length = 2 := by
  rw [length_excessProfile]
  decide

-- If largest excesses tie, the second-largest one decides the lexicographic comparison.
example : ([3, 1] : List ℝ) < [3, 2] := List.Lex.cons (List.Lex.rel (by norm_num))
