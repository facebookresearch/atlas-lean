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
    simp [hz] at hw
  · intro s _ v
    exact ⟨fun _ w => hz s v w, fun _ => ⟨v, rfl⟩⟩
  · rintro s _ u ⟨v, hv⟩
    simp [hz] at hv

private theorem isolated_rootComponent (T : Finset (Fin 1)) :
    isolated.RootComponent T ↔ T = Finset.univ := by
  constructor
  · rintro ⟨⟨u, hu⟩, _⟩
    apply Finset.eq_univ_of_forall
    intro v
    apply (hu v).mpr
    rw [Subsingleton.elim u v]
  · rintro rfl
    refine ⟨⟨0, fun v => ⟨fun _ => ?_, fun _ => Finset.mem_univ _⟩⟩, fun _ _ _ => rfl⟩
    rw [Subsingleton.elim (0 : Fin 1) v]

example : isolated.edgeRepresentation = {{((fun _ => 1), Diagram.Tag.root)}} := by
  classical
  have hc : isolated.completion = isolated := by
    apply Diagram.ext
    · ext u v
      simp [Diagram.completion, isolated]
    · ext u v
      simp [Diagram.completion, isolated]
    · rfl
  have hp (d : DecidableEq (Fin 1)) (s : Fin 1 → Fin 1 → Bool) (v : Fin 1) :
      (fun i => @Matrix.shortWalkCount _ _ d (isolated.oriented s) v (isolated.leaf i)) =
        fun _ => 1 := by
    let _ : DecidableEq (Fin 1) := d
    funext i
    simp only [Matrix.shortWalkCount, Fintype.card_fin, Finset.sum_range_one, pow_zero]
    rw [show isolated.leaf i = i from rfl, Subsingleton.elim v i]
    exact Matrix.one_apply_eq _
  have hl (a : Sym2 (Fin 1)) : isolated.linkContribution a = 0 := by
    refine Sym2.inductionOn a fun u v => ?_
    simp [Diagram.linkContribution, Diagram.linkTerm, isolated]
  have hr : isolated.rootTerm Finset.univ = {{((fun _ => 1), Diagram.Tag.root)}} := by
    rw [Diagram.rootTerm, ite_eq_left ((isolated_rootComponent _).mpr rfl)]
    congr 1
    ext x
    constructor
    · intro hx
      obtain ⟨⟨s, v⟩, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_singleton.mpr (congrArg (fun z => (z, Diagram.Tag.root)) (hp _ s v))
    · intro hx
      obtain rfl := Finset.mem_singleton.mp hx
      let s : Fin 1 → Fin 1 → Bool := fun _ _ => false
      refine Finset.mem_image.mpr ⟨(s, 0), ?_, ?_⟩
      · simp [Diagram.IsRooting, Diagram.IsOrientation, isolated, Diagram.oriented]
      · exact congrArg (fun z => (z, Diagram.Tag.root)) (hp _ s 0)
  rw [Diagram.edgeRepresentation, hc, Diagram.entries]
  have hd (u v : Fin 1) : isolated.arcs u v = 0 := rfl
  simp only [hd, Multiset.replicate_zero, Finset.sum_const_zero, hl, zero_add]
  rw [Finset.sum_eq_single Finset.univ]
  · exact hr
  · intro T _ hT
    exact ite_eq_right fun h => hT ((isolated_rootComponent T).mp h)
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
  fin_cases v <;> simp [Diagram.oriented, parallelArcs] at hv hd

/- The two internal vertices 0 and 1 share a reversible link; each has its own labelled child. -/
private def twoSided : Diagram 2 (Fin 4) where
  arcs u v := if (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) then 1 else 0
  links := {
    Adj := fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
    symm := ⟨fun _ _ h => h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩
    loopless := ⟨by rintro v (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> contradiction⟩ }
  leaf i := if i = 0 then 2 else 3

private def mark (b : Bool) (u v : Fin 4) : Bool :=
  if u = 0 ∧ v = 1 then b else !b

private def rootedMatrix (b : Bool) : Matrix (Fin 4) (Fin 4) ℕ :=
  fun u v => twoSided.arcs u v + if (u = 0 ∧ v = 1 ∧ b = true) ∨
      (u = 1 ∧ v = 0 ∧ b = false) then 1 else 0

private theorem twoSided_matrix (b : Bool) : twoSided.oriented (mark b) = rootedMatrix b := by
  ext u v
  unfold Diagram.oriented rootedMatrix
  have hadj : twoSided.links.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := Iff.rfl
  simp only [hadj]
  by_cases h : u = 0 ∧ v = 1
  · obtain ⟨rfl, rfl⟩ := h
    cases b <;> simp [mark]
  · cases b <;> simp [mark, h]

private theorem twoSided_rooting (b : Bool) : twoSided.IsRooting (mark b) := by
  constructor
  · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> cases b <;> decide
  · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) _ <;> rw [twoSided_matrix] <;> cases b <;> decide

example : twoSided.completion.links.Adj 0 1 := by
  refine ⟨Or.inl ⟨rfl, rfl⟩, fun h => ?_, fun h => ?_⟩
  · exact Bool.noConfusion (h _ (twoSided_rooting false))
  · exact Bool.noConfusion (h _ (twoSided_rooting true))

example (b : Bool) :
    ((fun i : Fin 2 => if (i = 1) ↔ b = true then 1 else 0), Diagram.Tag.tree) ∈
      twoSided.direction (if b then 0 else 1) (if b then 1 else 0) := by
  classical
  let v : Fin 4 := if b then 1 else 0
  unfold Diagram.direction
  apply (Diagram.mem_vectors (N := twoSided) (tag := Diagram.Tag.tree)
    (p := fun s z => s (if b then 0 else 1) v = true ∧ z = v)
    (x := ((fun i : Fin 2 => if (i = 1) ↔ b = true then 1 else 0), Diagram.Tag.tree))).mpr
  refine ⟨mark b, v, twoSided_rooting b, ⟨?_, rfl⟩, ?_⟩
  · cases b <;> decide
  · refine Prod.ext ?_ rfl
    change (fun i => @Matrix.shortWalkCount _ _ (fun a c => Classical.propDecidable (a = c))
      (twoSided.oriented (mark b)) v (twoSided.leaf i)) = _
    rw [twoSided_matrix, Subsingleton.elim (fun a c : Fin 4 => Classical.propDecidable (a = c))
      (instDecidableEqFin 4)]
    funext i
    cases b <;> fin_cases i <;> decide
