/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.NonBinaryUniversalTreeBased
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Boundary and spanning conditions for non-binary universal tree-based networks. -/

@[expose] public section

open Phylogenetics.UniversalNetwork

-- The ordinary degree-one convention does not give the isolated vertex a leaf.
example (G : SimpleGraph (Fin 1)) [DecidableRel G.Adj] (x : Fin 1) : G.degree x ≠ 1 := by
  have h : G = ⊥ := Subsingleton.elim ..
  subst G
  simp

-- A larger finite tree cannot rescue that convention by having just one degree-one vertex.
example {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.IsTree) : ¬ ∃! v, G.degree v = 1 := by
  rintro ⟨v, _, hu⟩
  obtain ⟨a, b, hab, ha, hb⟩ := h.exists_ne_and_degree_eq_one
  exact hab ((hu a ha).trans (hu b hb).symm)

-- An isolated base tree cannot be displayed as a *spanning* subdivision on two vertices.
example (N : Diagram 1) (hN : N.size = 2) :
    ¬ HasSpanningSubdivision UnrootedTree.singleton.diagram N := by
  rintro ⟨_, _, _, e, _, _, hz, hend, _⟩
  change e 0 + 1 = N.size at hend
  omega

-- Cutting the outgroup edge on two taxa gives one vertex; restoring it gives exactly one edge.
private def oneTaxon : Tree 1 where
  forks := 0
  nonempty := by decide
  parent := Fin.elim0
  earlier i := i.elim0
  branching i := i.elim0

-- The rooted target family includes the non-binary three-leaf star, not just binary trees.
private def ternaryStar : Tree 3 where
  forks := 1
  nonempty := by decide
  parent := fun _ => 0
  earlier i := by simp
  branching p := ⟨0, 1, by decide, Subsingleton.elim .., Subsingleton.elim ..⟩

example : HasSpanningSubdivision ternaryStar.diagram ternaryStar.diagram := by
  refine ⟨ternaryStar.isTreePresentation, Or.inl ?_, id, id, Set.bijOn_id _, strictMono_id,
    rfl, rfl, fun _ => rfl, ?_⟩
  · rintro _ _ ⟨i, rfl, rfl⟩; exact ternaryStar.earlier i
  · intro p i _ h
    exact ⟨h, fun j h₁ h₂ => by change i < j at h₁; change j < i + 1 at h₂; omega⟩

example : (UnrootedTree.outgroup oneTaxon).diagram.arc 0 1 ∧
    (UnrootedTree.outgroup oneTaxon).diagram.arc 1 0 ∧
    (UnrootedTree.outgroup oneTaxon).diagram.label 0 ≠
      (UnrootedTree.outgroup oneTaxon).diagram.label 1 := by
  exact ⟨rfl, rfl, Nat.zero_ne_one⟩

-- The binary quartet has cherries {0,1} and {4,5}, joined by the edge 2--3.
private def quartet : Diagram 4 where
  size := 6
  label x := if x.val < 2 then x.val else x.val + 2
  arc u v := (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) ∨
    (u = 3 ∧ (v = 2 ∨ v = 4 ∨ v = 5)) ∨ ((u = 0 ∨ u = 1) ∧ v = 2) ∨
    ((u = 4 ∨ u = 5) ∧ v = 3)

-- Centre 2 has two earlier neighbors. The old block equations sent the first two edges along
-- 0--2--3 and 1--2--3 in the quartet, reusing 2--3. They are not a subdivision certificate.
private def starCenterTwo : Diagram 4 where
  size := 5
  label x := if x.val < 2 then x.val else x.val + 1
  arc u v := (u = 2 ∧ v < 5 ∧ v ≠ 2) ∨ (v = 2 ∧ u < 5 ∧ u ≠ 2)

example : ¬ HasSpanningSubdivision starCenterTwo quartet := by
  rintro ⟨ht, _⟩
  have h := ht.1 1 (by decide)
  have h₀ : 0 < 2 ∧ starCenterTwo.arc 0 2 := ⟨by decide, Or.inr (by decide)⟩
  have h₁ : 1 < 2 ∧ starCenterTwo.arc 1 2 := ⟨by decide, Or.inr (by decide)⟩
  exact Nat.zero_ne_one (h.unique h₀ h₁)

-- Even in valid outgroup coordinates the four-leaf star cannot embed: its centre would have
-- four distinct neighbors in a graph of maximum degree three.
example : ¬ HasSpanningSubdivision (UnrootedTree.outgroup ternaryStar).diagram quartet := by
  rintro ⟨_, _, s, e, hs, hm, hz, hend, _, paths⟩
  change e 4 + 1 = 6 at hend
  have h₀ := hm (show 0 < 1 by decide)
  have h₁ := hm (show 1 < 2 by decide)
  have h₂ := hm (show 2 < 3 by decide)
  have h₃ := hm (show 3 < 4 by decide)
  have sep {a b : ℕ} (hab : a < b) (hb : b < 6) : s a ≠ s b := fun he =>
    hab.ne (hs.injOn (show a < 6 by omega) hb he)
  have rootPath := paths 0 0 (by decide) rfl
  simp only [Nat.reduceAdd] at rootPath
  have back : quartet.arc (s (e 1 - 1)) (s (e 1)) := by
    by_cases he : e 1 = 1
    · simpa only [hz, he, Nat.reduceSub, Nat.zero_add] using rootPath.1
    · have h := rootPath.2 (e 1 - 1) (by omega) (by omega)
      rwa [show e 1 - 1 + 1 = e 1 by omega] at h
  have a := (paths 1 1 (by decide) (Or.inl ⟨⟨0, by decide⟩, rfl, rfl⟩)).1
  have b := (paths 1 2 (by decide) (Or.inl ⟨⟨1, by decide⟩, rfl, rfl⟩)).1
  have c := (paths 1 3 (by decide) (Or.inl ⟨⟨2, by decide⟩, rfl, rfl⟩)).1
  have degree {z w x y t : ℕ} (hw : quartet.arc w z) (hx : quartet.arc z x)
      (hy : quartet.arc z y) (ht : quartet.arc z t) :
      w = x ∨ w = y ∨ w = t ∨ x = y ∨ x = t ∨ y = t := by
    dsimp [quartet] at *
    omega
  simp only [Nat.reduceAdd] at a b c
  rcases degree back a b c with h | h | h | h | h | h <;> exact sep (by omega) (by omega) h
