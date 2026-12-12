/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.SemidirectedMuDistance
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-! An isolated labelled vertex is both a leaf and its own root component.
Two parallel arcs can force a hybrid child; marking an unrelated link must not change them. -/

open Phylogenetics.EdgeMu

private def isolated : Diagram 1 (Fin 1) := ⟨0, ⊥, id⟩

example : isolated.StronglyTreeChild := by
  have hor (s : Fin 1 → Fin 1 → Bool) : isolated.IsRooting s := by
    simp [Diagram.IsRooting, Diagram.IsOrientation, isolated]
  have hz (s : Fin 1 → Fin 1 → Bool) (u v : Fin 1) : isolated.oriented s u v = 0 := by
    simp [Diagram.oriented, isolated]
  refine ⟨⟨?_, ⟨_, hor (fun _ _ => false)⟩, Function.injective_id, ?_⟩, ?_⟩
  · intro s _ v p
    obtain ⟨w, _, hw⟩ := Relation.TransGen.tail'_iff.mp p
    simpa [hz] using hw
  · intro s _ v
    exact ⟨fun _ w => hz s v w, fun _ => ⟨v, rfl⟩⟩
  · rintro s _ u ⟨v, hv⟩
    simpa [hz] using hv

private def parallelArcs : Diagram 1 (Fin 2) :=
  ⟨fun u v => if u = 0 ∧ v = 1 then 2 else 0, ⊥, fun _ => 1⟩

example (s : Fin 2 → Fin 2 → Bool) : parallelArcs.oriented s 0 1 = 2 := by
  simp [Diagram.oriented, parallelArcs]

example : ¬ parallelArcs.StronglyTreeChild := by
  intro h
  let s : Fin 2 → Fin 2 → Bool := fun _ _ => false
  have hs : parallelArcs.IsRooting s := by
    simp [Diagram.IsRooting, Diagram.IsOrientation, parallelArcs]
  obtain ⟨v, hv, hd⟩ := h.2 s hs 0 ⟨1, by simp [Diagram.oriented, parallelArcs]⟩
  fin_cases v <;> simp [Diagram.oriented, parallelArcs, Fin.sum_univ_two] at hv hd
