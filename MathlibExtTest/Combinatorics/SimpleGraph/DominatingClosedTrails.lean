/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DominatingClosedTrails
import Mathlib.Combinatorics.SimpleGraph.Star
import all Mathlib.Combinatorics.SimpleGraph.Walk.Counting

open SimpleGraph LineTrails

-- The triangle 0-1-2 has one private pendant edge at each vertex, ending at 3,4,5.
private abbrev joined (i j : Fin 6) : Prop := (i.val < 3 ∧ j.val < 3) ∨ i.val + 3 = j.val
private def net : SimpleGraph (Fin 6) := fromRel joined
private instance : DecidableRel net.Adj := inferInstanceAs
  (DecidableRel (fun i j : Fin 6 => i ≠ j ∧ (joined i j ∨ joined j i)))
private def triangle : net.Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil))
private lemma edges : Fintype.card net.edgeSet = 6 := by decide +kernel
private lemma tr : triangle.IsTrail := ⟨by decide +kernel⟩
private lemma covers : covered triangle = Finset.univ := by decide +kernel

-- The witness travels only three edges. Counting traversed rather than met edges would miss half.
example : triangle.length = 3 ∧ (covered triangle).card = 6 :=
  ⟨rfl, by rw [covers, Finset.card_univ, edges]⟩
example : net.lineGraph.IsHamiltonian := by
  apply (hamiltonian_iff (G := net) (by rw [edges]; decide)).mpr
  refine ⟨0, triangle, tr, ?_⟩
  intro e; apply (mem_covered triangle e).mp; rw [covers]; exact Finset.mem_univ _
example (k : ℕ) : (∃ (e : net.edgeSet) (c : net.lineGraph.Walk e e), c.IsCycle ∧ c.length = k) ↔
    3 ≤ k ∧ k ≤ 6 := by
  rw [length_iff]; apply and_congr_right; intro h; constructor
  · rintro ⟨a, p, _, _, hi⟩; exact hi.trans ((covered p).card_le_univ.trans_eq edges)
  · intro hi; exact ⟨0, triangle, tr, h, by simpa only [covers, Finset.card_univ, edges] using hi⟩

private def spoke (i : Fin 3) : net.edgeSet := ⟨s((i.castLE (by decide) : Fin 6),
    (⟨i.val + 3, by omega⟩ : Fin 6)), by
  rw [mem_edgeSet]; unfold net; rw [fromRel_adj]; refine ⟨fun e => ?_, Or.inl (Or.inr rfl)⟩
  have := congrArg Fin.val e; dsimp at this; omega⟩
-- Require two pendant edges and forbid the third: the closed triangle certifies a 5-cycle.
example : ∃ (e : net.edgeSet) (c : net.lineGraph.Walk e e), c.IsCycle ∧ c.length = 5 ∧
    (∀ f ∈ ({spoke 0, spoke 1} : Finset _), f ∈ c.support) ∧
    ∀ f ∈ c.support, f ∈ Finset.univ.erase (spoke 2) := by
  apply (constrained (G := net) _ _ 5).mpr
  refine ⟨by decide, 0, triangle, tr, ?_⟩; decide +kernel

-- The empty trail certifies the claw, but not the four-vertex path.
private abbrev claw := starGraph (0 : Fin 4)
example : spectrum claw = {3} := by decide +kernel
example : claw.lineGraph.IsHamiltonian := by
  apply (forest_hamiltonian (isAcyclic_starGraph _) (by decide +kernel)).mpr
  exact ⟨0, by decide +kernel⟩
private local instance pathDec : DecidableRel (pathGraph 4).Adj := fun i j =>
  decidable_of_iff (i.val + 1 = j.val ∨ j.val + 1 = i.val) pathGraph_adj.symm
example : ¬(pathGraph 4).lineGraph.IsHamiltonian := by
  rw [forest_hamiltonian (isAcyclic_pathGraph 4) (by decide +kernel)]; decide +kernel

-- The two-edge star is covered by its centre but its two-vertex line graph has no cycle.
example : ¬(starGraph (0 : Fin 3)).lineGraph.IsHamiltonian := by
  apply not_isHamiltonian_of_card_eq_two; decide +kernel

-- Verify that stationary steps alone cannot certify the six-edge example, and check the
-- length enumeration independently of the displayed triangle witness.
example : ¬∃ x : Fin 6, ∀ e : net.edgeSet, x ∈ e.val := by decide +kernel
example : spectrum net = {3, 4, 5, 6} := by decide +kernel
