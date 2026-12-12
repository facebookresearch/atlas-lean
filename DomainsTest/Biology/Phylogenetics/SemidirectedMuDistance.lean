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

open Classical in
private theorem vectors_singleton {l : ℕ} {V : Type*} [Fintype V] (N : Diagram l V)
    (tag : Diagram.Tag) (p : (V → V → Bool) → V → Prop) (f : Fin l → ℕ)
    (hw : ∃ s v, N.IsRooting s ∧ p s v) (hv : ∀ s v, N.IsRooting s → p s v → ∀ i,
      (N.oriented s).shortWalkCount v (N.leaf i) = f i) : N.vectors tag p = {(f, tag)} := by
  ext x
  rw [Diagram.mem_vectors, Finset.mem_singleton]
  constructor
  · rintro ⟨s, v, hs, hp, rfl⟩
    exact Prod.ext (funext (hv s v hs hp)) rfl
  · rintro rfl
    obtain ⟨s, v, hs, hp⟩ := hw
    exact ⟨s, v, hs, hp, Prod.ext (funext (hv s v hs hp)) rfl⟩

private theorem singleton_ne_vectors {l : ℕ} {V : Type*} [Fintype V] (N : Diagram l V)
    (p : (V → V → Bool) → V → Prop) (f : Fin l → ℕ) {a b : Diagram.Tag} (hab : a ≠ b) :
    ({(f, a)} : Finset _) ≠ N.vectors b p := by
  intro h
  have hm : (f, a) ∈ N.vectors b p := h ▸ Finset.mem_singleton_self _
  obtain ⟨_, _, _, _, he⟩ := Diagram.mem_vectors.mp hm
  exact hab (congrArg Prod.snd he).symm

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

-- The full representation contains exactly two copies of the hybrid singleton, not one.
example : parallelArcs.edgeRepresentation.count {((fun _ => 1), Diagram.Tag.hybrid)} = 2 := by
  classical
  let H : Finset ((Fin 1 → ℕ) × Diagram.Tag) := {((fun _ => 1), Diagram.Tag.hybrid)}
  have hc : parallelArcs.completion = parallelArcs := by
    apply Diagram.ext
    · ext u v; simp [Diagram.completion, parallelArcs]
    · ext u v; simp [Diagram.completion, parallelArcs]
    · rfl
  have he : parallelArcs.directedEntry 1 = H := by
    have hdeg : 1 < ∑ w, parallelArcs.arcs w 1 := by decide
    rw [Diagram.directedEntry, ite_eq_left hdeg]
    apply vectors_singleton parallelArcs .hybrid (fun _ v => v = 1) (fun _ => 1)
    · exact ⟨fun _ _ => false, 1, by simp [Diagram.IsRooting, Diagram.IsOrientation, parallelArcs],
        rfl⟩
    · intro s v _ h i
      subst v
      have hm : parallelArcs.oriented s = parallelArcs.arcs := by
        ext u v; simp [Diagram.oriented, parallelArcs]
      rw [hm, Subsingleton.elim (fun a b : Fin 2 => Classical.propDecidable (a = b))
        (instDecidableEqFin 2)]
      fin_cases i
      decide
  have hl (a : Sym2 (Fin 2)) : parallelArcs.linkContribution a = 0 :=
    Sym2.inductionOn a fun _ _ => by simp [Diagram.linkContribution, Diagram.linkTerm, parallelArcs]
  have hr (T : Finset (Fin 2)) : (parallelArcs.rootTerm T).count H = 0 := by
    unfold Diagram.rootTerm
    split
    · exact Multiset.count_singleton _ _ |>.trans (ite_eq_right
        (singleton_ne_vectors parallelArcs _ (fun _ => 1) (by decide : Diagram.Tag.hybrid ≠ .root)))
    · simp
  change parallelArcs.edgeRepresentation.count H = 2
  rw [Diagram.edgeRepresentation, hc, Diagram.entries]
  simp only [hl, Finset.sum_const_zero, add_zero, Multiset.count_add, Multiset.count_sum', hr]
  have ha (u v : Fin 2) : parallelArcs.arcs u v = (if u = 0 ∧ v = 1 then 2 else 0) := rfl
  simp [Fin.sum_univ_two, ha, he, Multiset.count_replicate_self]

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

-- In the rooting pointing right the child has vector (0,1); pointing left gives (1,0).
example (b : Bool) : twoSided.IsRooting (mark b) ∧
    mark b (if b then 0 else 1) (if b then 1 else 0) = true ∧ ∀ i,
      (twoSided.oriented (mark b)).shortWalkCount (if b then 1 else 0) (twoSided.leaf i) =
        if (i = 1) ↔ b = true then 1 else 0 := by
  refine ⟨twoSided_rooting b, ?_, fun i => ?_⟩
  · cases b <;> decide
  · rw [twoSided_matrix]
    cases b <;> fin_cases i <;> decide

private def sourceEnd (b : Bool) : Fin 4 := if b then 0 else 1
private def childEnd (b : Bool) : Fin 4 := if b then 1 else 0
private def childVector (b : Bool) (i : Fin 2) : ℕ := if (i = 1) ↔ b = true then 1 else 0

private theorem twoSided_direction (b : Bool) :
    twoSided.direction (sourceEnd b) (childEnd b) = {(childVector b, Diagram.Tag.tree)} := by
  apply vectors_singleton twoSided .tree
    (fun s z => s (sourceEnd b) (childEnd b) = true ∧ z = childEnd b) (childVector b)
  · refine ⟨mark b, childEnd b, twoSided_rooting b, ?_, rfl⟩
    cases b <;> decide
  · intro s v hs ⟨hd, hv⟩ i
    subst v
    have h01 := hs.1 0 1 (Or.inl ⟨rfl, rfl⟩)
    have hmarks (u v : Fin 4) (ha : twoSided.links.Adj u v) : s u v = mark b u v := by
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases b <;>
        cases h : s 0 1 <;> cases h' : s 1 0 <;> simp_all [sourceEnd, childEnd, mark]
    have hmat : twoSided.oriented s = twoSided.oriented (mark b) := by
      ext u v
      by_cases ha : twoSided.links.Adj u v
      · simp [Diagram.oriented, ha, hmarks u v ha]
      · simp [Diagram.oriented, ha]
    rw [hmat, twoSided_matrix,
      Subsingleton.elim (fun a c : Fin 4 => Classical.propDecidable (a = c)) (instDecidableEqFin 4)]
    cases b <;> fin_cases i <;> decide

-- One unordered link contributes one occurrence of the two-element set, not two singletons.
example : twoSided.linkContribution s(0, 1) =
    {{(childVector false, Diagram.Tag.tree), (childVector true, Diagram.Tag.tree)}} := by
  change twoSided.linkTerm 0 1 = _
  rw [Diagram.linkTerm, ite_eq_left (show twoSided.links.Adj 0 1 from Or.inl ⟨rfl, rfl⟩)]
  have hf : twoSided.direction 1 0 = _ := twoSided_direction false
  have ht : twoSided.direction 0 1 = _ := twoSided_direction true
  rw [hf, ht]
  simp [Finset.pair_comm]
