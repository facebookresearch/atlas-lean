/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TreeDiameterSweeps
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Diameter sweeps with ties and without the tree assumption

The star has tied farthest leaves. A square cycle and a complete graph missing one edge
separately refute the two conclusions if only connectedness is assumed.
-/

namespace SimpleGraph.TreeSweepTests

private def table {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) : ℕ := if x = y then 0 else if G.Adj x y then 1 else 2

private theorem dist_table {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (conn : G.Connected) (routes : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj z y)
    (x y : V) : G.dist x y = table G x y := by
  unfold table; split_ifs with same adj
  · subst y; exact dist_self
  · exact dist_eq_one_iff_adj.mpr adj
  · obtain ⟨z, left, right⟩ := routes x y same adj
    have ub := conn.dist_triangle (u := x) (v := z) (w := y)
    rw [dist_eq_one_iff_adj.mpr left, dist_eq_one_iff_adj.mpr right] at ub
    have := conn.one_lt_dist_of_ne_of_not_adj same adj; omega

private abbrev star := starGraph (0 : Fin 5)
private theorem star_table : ∀ x y, star.dist x y = table star x y :=
  dist_table (connected_starGraph (0 : Fin 5))
    (by decide : ∀ x y, x ≠ y → ¬ star.Adj x y → ∃ z, star.Adj x z ∧ star.Adj z y)

-- Starting at the center, *any* leaf can be first and any other leaf can be second.
example (a b : Fin 5) (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b) :
    star.dist a b = star.diam ∧ star.diam = 2 ∧
      ∀ v, star.eccent v = (max (star.dist v a) (star.dist v b) : ℕ) := by
  have hu : ∀ x, star.dist 0 x ≤ star.dist 0 a := by
    simp only [star_table]; exact (by decide : ∀ i : Fin 5, i ≠ 0 → ∀ x,
      table star 0 x ≤ table star 0 i) a ha
  have hv : ∀ x, star.dist a x ≤ star.dist a b := by
    simp only [star_table]; exact (by decide : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ x,
      table star i x ≤ table star i j) a b ha hb ne
  have d := (isTree_starGraph (0 : Fin 5)).two_sweep_dist_eq_diam hu hv
  refine ⟨d, ?_, (isTree_starGraph (0 : Fin 5)).eccent_eq_max_dist_of_diameter d⟩
  rw [← d, star_table]
  exact (by decide : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → table star i j = 2) a b ha hb ne

example : (pathGraph 1).dist 0 0 = (pathGraph 1).diam := by
  have h : (pathGraph 1).IsTree := isTree_pathGraph_add_one 0
  apply h.two_sweep_dist_eq_diam (s := 0) <;> intro x <;> rw [Subsingleton.elim x (0 : Fin 1)]

-- In C₄, vertices 0 and 2 realize the diameter. Both are neighbors of 1, but 1
-- has distance two to 3. Thus this diameter pair does not certify its eccentricity.
private abbrev squareCycle := cycleGraph 4
private theorem cycle_conn : squareCycle.Connected := connected_cycleGraph_add_one
private theorem cycle_table : ∀ x y, squareCycle.dist x y = table squareCycle x y :=
  dist_table cycle_conn (by decide : ∀ x y, x ≠ y → ¬ squareCycle.Adj x y →
    ∃ z, squareCycle.Adj x z ∧ squareCycle.Adj z y)

example : squareCycle.dist 0 2 = squareCycle.diam ∧
    (max (squareCycle.dist 1 0) (squareCycle.dist 1 2) : ℕ) < squareCycle.eccent 1 := by
  obtain ⟨a, b, hab⟩ := squareCycle.exists_dist_eq_diam
  have upper : squareCycle.diam ≤ 2 := by
    rw [← hab, cycle_table]; exact (by decide : ∀ x y, table squareCycle x y ≤ 2) a b
  have lb := squareCycle.dist_le_diam (u := 0) (v := 2) (connected_iff_ediam_ne_top.mp cycle_conn)
  have far : ((squareCycle.dist 1 3 : ℕ) : ℕ∞) ≤ squareCycle.eccent 1 :=
    (cycle_conn.preconnected 1 3).coe_dist_eq_edist.trans_le squareCycle.edist_le_eccent
  simp only [cycle_table] at lb far ⊢
  refine ⟨le_antisymm lb ?_, lt_of_lt_of_le ?_ far⟩
  · exact upper.trans_eq (by decide)
  · decide

-- Diamond with tips 2 and 3: 0 and 1 are universal. From 0, the tied choice 1 is a
-- legal farthest vertex, but the sweep from 1 returns distance 1 instead of diameter 2.
private def diamond : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ (x < 2 ∨ y < 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
private instance : DecidableRel diamond.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (x < 2 ∨ y < 2)))
private theorem diamond_conn : diamond.Connected := by
  apply diamond.connected_iff_exists_forall_reachable.mpr
  refine ⟨0, fun x => ?_⟩
  by_cases eq : x = 0
  · subst x; rfl
  · exact (show diamond.Adj 0 x from ⟨Ne.symm eq, Or.inl (by decide)⟩).reachable
private theorem diamond_table : ∀ x y, diamond.dist x y = table diamond x y :=
  dist_table diamond_conn
    (by decide : ∀ x y, x ≠ y → ¬ diamond.Adj x y → ∃ z, diamond.Adj x z ∧ diamond.Adj z y)

example : (∀ x, diamond.dist 0 x ≤ diamond.dist 0 1) ∧
    (∀ x, diamond.dist 1 x ≤ diamond.dist 1 0) ∧ diamond.dist 1 0 < diamond.diam := by
  simp only [diamond_table]
  refine ⟨by decide, by decide, ?_⟩
  have lb := diamond.dist_le_diam (u := 2) (v := 3) (connected_iff_ediam_ne_top.mp diamond_conn)
  rw [diamond_table, show table diamond 2 3 = 2 by decide] at lb
  exact lt_of_lt_of_le (by decide : table diamond 1 0 < 2) lb

end SimpleGraph.TreeSweepTests
