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

private theorem isolated_rootComponent (T : Finset (Fin 1)) :
    isolated.RootComponent T ↔ T = Finset.univ := by
  constructor
  · rintro ⟨⟨u, hu⟩, _⟩
    apply Finset.eq_univ_of_forall
    intro v
    apply (hu v).mpr
    rw [Subsingleton.elim u v]
    exact .refl
  · rintro rfl
    refine ⟨⟨0, fun v => ⟨fun _ => ?_, fun _ => Finset.mem_univ _⟩⟩, fun _ _ _ => rfl⟩
    rw [Subsingleton.elim (0 : Fin 1) v]
    exact .refl

example : isolated.edgeRepresentation = {{((fun _ => 1), Diagram.Tag.root)}} := by
  classical
  have hc : isolated.completion = isolated := by
    apply Diagram.ext
    · ext u v
      simp [Diagram.completion, isolated]
    · ext u v
      simp [Diagram.completion, isolated]
    · rfl
  have hz (s : Fin 1 → Fin 1 → Bool) (u v : Fin 1) : isolated.oriented s u v = 0 := by
    simp [Diagram.oriented, isolated]
  have hp (s : Fin 1 → Fin 1 → Bool) (v : Fin 1) :
      (fun i => (isolated.oriented s).shortWalkCount v (isolated.leaf i)) = fun _ => 1 := by
    funext i
    simp [Matrix.shortWalkCount, isolated, Matrix.one_apply, Subsingleton.elim v i]
  have hl (a : Sym2 (Fin 1)) : isolated.linkContribution a = 0 := by
    refine Sym2.inductionOn a fun u v => ?_
    simp [Diagram.linkContribution, Diagram.linkTerm, isolated]
  have hr : isolated.rootTerm Finset.univ = {{((fun _ => 1), Diagram.Tag.root)}} := by
    rw [Diagram.rootTerm, if_pos ((isolated_rootComponent _).mpr rfl)]
    congr 1
    ext x
    constructor
    · intro hx
      obtain ⟨⟨s, v⟩, _, rfl⟩ := Finset.mem_image.mp hx
      simpa only [Finset.mem_singleton, hp]
    · intro hx
      obtain rfl := Finset.mem_singleton.mp hx
      let s : Fin 1 → Fin 1 → Bool := fun _ _ => false
      refine Finset.mem_image.mpr ⟨(s, 0), ?_, ?_⟩
      · simp [Diagram.IsRooting, Diagram.IsOrientation, isolated, Diagram.oriented]
      · exact congrArg (fun z => (z, Diagram.Tag.root)) (hp s 0)
  rw [Diagram.edgeRepresentation, hc, Diagram.entries]
  have hd (u v : Fin 1) : isolated.arcs u v = 0 := rfl
  simp only [hd, Multiset.replicate_zero, Finset.sum_const_zero, hl, zero_add]
  rw [Finset.sum_eq_single Finset.univ]
  · exact hr
  · intro T _ hT
    exact if_neg fun h => hT ((isolated_rootComponent T).mp h)
  · simp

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
