/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.EvenShiloach
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Bounded-depth Even–Shiloach tests

A diamond with a pendant vertex and duplicate adjacency entries exercises finite increases,
parent replacement without a level change, disconnection, cutoff clipping, and local scans.
-/

namespace CSLibExtTest.ComputerScience.EvenShiloach

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.EvenShiloach

private def diamond : DirectedAdjacency (Fin 5) where
  vertices := [0, 1, 2, 3, 4]
  vertices_nodup := by decide
  vertices_complete := by decide
  adjacency v := match v.val with
    | 0 => [1, 2, 2]
    | 1 => [0, 3]
    | 2 => [0, 3]
    | 3 => [1, 2, 4]
    | _ => [3]

private def deleted : DirectedAdjacency (Fin 5) :=
  { diamond with adjacency := fun v => match v.val with
    | 0 => [2, 2]
    | 1 => [3]
    | 2 => [0, 3]
    | 3 => [1, 2, 4]
    | _ => [3] }

private theorem diamond_undirected : ∀ u v, diamond.Edge u v → diamond.Edge v u := by
  unfold DirectedAdjacency.Edge
  decide

private theorem diamond_loopless : ∀ v, ¬ diamond.Edge v v := by
  unfold DirectedAdjacency.Edge
  decide

private theorem deletion : DeletesEdge diamond deleted 0 1 := by
  unfold DeletesEdge DirectedAdjacency.Edge
  decide

private def height (v : Fin 5) : ℕ := match v.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | _ => 3

private theorem height_edges : ∀ u v, diamond.Edge u v → height v ≤ height u + 1 := by
  unfold DirectedAdjacency.Edge
  decide

private theorem height_walks (v : Fin 5) : diamond.Walk (height v) 0 v := by
  fin_cases v
  · exact Relation.RelatesInSteps.refl _
  · exact Relation.RelatesInSteps.single (by unfold DirectedAdjacency.Edge; decide)
  · exact Relation.RelatesInSteps.single (by unfold DirectedAdjacency.Edge; decide)
  · exact Relation.RelatesInSteps.tail _ (1 : Fin 5) _ 1
      (Relation.RelatesInSteps.single (by unfold DirectedAdjacency.Edge; decide))
      (by unfold DirectedAdjacency.Edge; decide)
  · exact Relation.RelatesInSteps.tail _ (3 : Fin 5) _ 2
      (Relation.RelatesInSteps.tail _ (1 : Fin 5) _ 1
        (Relation.RelatesInSteps.single (by unfold DirectedAdjacency.Edge; decide))
        (by unfold DirectedAdjacency.Edge; decide))
      (by unfold DirectedAdjacency.Edge; decide)

private theorem diamond_distance (v : Fin 5) :
    (BreadthFirstSearch.bfs diamond 0).distance v = some (height v) := by
  apply (BreadthFirstSearch.distance_eq_some_iff_shortest diamond 0 v (height v)).mpr
  refine ⟨height_walks v, ?_⟩
  intro n hwalk
  simpa [height] using hwalk.apply_le_apply_add height height_edges

private theorem diamond_bounded (depth : ℕ) (v : Fin 5) :
    boundedDistance diamond 0 depth v = cutoff depth (height v) := by
  simp [boundedDistance, diamond_distance]

private def initial : TreeState (Fin 5) where
  level v := match v.val with
    | 0 => 0
    | 1 => 1
    | 2 => 1
    | 3 => 2
    | _ => 3
  parent v := match v.val with
    | 0 => none
    | 1 => some 0
    | 2 => some 0
    | 3 => some 1
    | _ => some 3

private theorem initial_tree : IsTree diamond 0 3 initial := by
  constructor
  · intro v
    rw [diamond_bounded]
    fin_cases v <;> decide
  · intro v
    fin_cases v <;> simp [ParentAt, initial, DirectedAdjacency.Edge, diamond]
    all_goals first | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩

private def increased : TreeState (Fin 5) :=
  { initial with
    level := fun v => if v = 1 then 3 else initial.level v
    parent := fun v => if v = 1 then some 3 else initial.parent v }

private def repaired : TreeState (Fin 5) :=
  { increased with parent := fun v => if v = 3 then some 2 else increased.parent v }

private theorem increase_step :
    Examine deleted 0 3 ⟨initial, [1]⟩ ⟨increased, [3]⟩ := by
  refine ⟨1, [], rfl, ?_, ?_, ?_, Or.inr ?_⟩
  · simp [increased, updatedLevel, initial, deleted, diamond, neighborMinimum, cutoff]
    decide
  · simp [ParentAt, increased, initial, deleted, diamond, DirectedAdjacency.Edge]
    exact ⟨3, by decide⟩
  · intro other h
    simp [increased, h]
  · decide

private theorem repair_step : Examine deleted 0 3 ⟨increased, [3]⟩ ⟨repaired, []⟩ := by
  refine ⟨3, [], rfl, ?_, ?_, ?_, Or.inl ?_⟩
  · simp [repaired, increased, updatedLevel, initial, deleted, diamond, neighborMinimum, cutoff]
    decide
  · simp [ParentAt, repaired, increased, initial, deleted, diamond, DirectedAdjacency.Edge]
    exact ⟨2, by decide⟩
  · intro other h
    simp [repaired, h]
  · decide

private theorem repaired_tree : IsTree deleted 0 3 repaired := by
  have hstart : Relation.ReflTransGen (Examine deleted 0 3)
      ⟨initial, [0, 1]⟩ ⟨initial, [1]⟩ := by
    apply Relation.ReflTransGen.single
    refine ⟨0, [1], rfl, ?_, ?_, ?_, Or.inl ?_⟩
    · simp [updatedLevel, initial]
    · simp [ParentAt, initial]
    · intro other _
      exact ⟨rfl, rfl⟩
    · decide
  have hreach := (hstart.tail increase_step).tail repair_step
  exact (bounded_depth_deletion_correct diamond 0 3 diamond_undirected diamond_loopless).2
    deleted 0 1 (by unfold DirectedAdjacency.Edge; decide) deletion initial initial_tree |>.2.2.1 _ hreach rfl

example : increased.level 1 = 3 ∧ increased.level 3 = 2 ∧
    increased.parent 3 = some 1 ∧ repaired.level 3 = 2 ∧ repaired.parent 3 = some 2 := by decide

example : boundedDistance deleted 0 3 1 = 3 ∧ boundedDistance deleted 0 3 3 = 2 := by
  exact ⟨(repaired_tree.1 1).symm, (repaired_tree.1 3).symm⟩

example : boundedDistance deleted 0 2 1 = ⊤ := by
  have h : boundedDistance deleted 0 3 1 = 3 := (repaired_tree.1 1).symm
  cases hd : (BreadthFirstSearch.bfs deleted 0).distance 1 with
  | none => simp [boundedDistance, hd]
  | some n =>
      have hc : cutoff 3 (n : WithTop ℕ) = 3 := by simpa [boundedDistance, hd] using h
      by_cases hn : n ≤ 2
      · have hn3 : n ≤ 3 := by omega
        have heq : (n : WithTop ℕ) = 3 := by simpa [cutoff, hn3] using hc
        have hle : (n : WithTop ℕ) ≤ 2 := WithTop.coe_le_coe.mpr hn
        rw [heq] at hle
        exact ((by decide : ¬ (3 : WithTop ℕ) ≤ 2) hle).elim
      · simp [boundedDistance, hd, cutoff, hn]

example : boundedDistance diamond 0 0 0 = 0 ∧
    ∀ v : Fin 5, v ≠ 0 → boundedDistance diamond 0 0 v = ⊤ := by
  simp only [diamond_bounded]
  decide

private def disconnected : DirectedAdjacency (Fin 5) :=
  { diamond with adjacency := fun v => match v.val with
    | 0 => [1, 2, 2]
    | 1 => [0, 3]
    | 2 => [0, 3]
    | 3 => [1, 2]
    | _ => [] }

example : DeletesEdge diamond disconnected 3 4 := by
  unfold DeletesEdge DirectedAdjacency.Edge
  decide

private theorem disconnected_distance (depth : ℕ) : boundedDistance disconnected 0 depth 4 = ⊤ := by
  cases hd : (BreadthFirstSearch.bfs disconnected 0).distance 4 with
  | none => simp [boundedDistance, hd]
  | some n =>
      have hw := ((BreadthFirstSearch.distance_eq_some_iff_shortest disconnected 0 4 n).mp hd).1
      cases n with
      | zero => have h := hw.zero; contradiction
      | succ n =>
          obtain ⟨v, _, hedge⟩ := hw.succ
          have hno : ∀ v, ¬ disconnected.Edge v 4 := by unfold DirectedAdjacency.Edge; decide
          exact (hno v hedge).elim

example : ∃ final : Configuration (Fin 5),
    Relation.ReflTransGen (Examine disconnected 0 3) ⟨initial, [3, 4]⟩ final ∧
    final.pending = [] ∧ final.tree.level 4 = ⊤ ∧ final.tree.parent 4 = none := by
  have hd : DeletesEdge diamond disconnected 3 4 := by
    unfold DeletesEdge DirectedAdjacency.Edge
    decide
  obtain ⟨final, hreach, hqueue, htree⟩ :=
    ((bounded_depth_deletion_correct diamond 0 3 diamond_undirected diamond_loopless).2
      disconnected 3 4 (by unfold DirectedAdjacency.Edge; decide) hd initial initial_tree).2.1
      ⟨initial, [3, 4]⟩ .refl
  have htop : final.tree.level 4 = ⊤ := (htree.1 4).trans (disconnected_distance 3)
  exact ⟨final, hreach, hqueue, htop, (htree.2 4).1.mpr (Or.inr htop)⟩

private theorem resumed_scan : increased.level 0 = 0 ∧
    (∀ vertex, initial.level vertex ≤ increased.level vertex ∧
      increased.level vertex ≤ boundedDistance deleted 0 3 vertex ∧
      (increased.level vertex = ⊤ ∨ increased.level vertex ≤ (3 : WithTop ℕ))) ∧
    increased.level 3 ≤ cutoff 3 (neighborMinimum (deleted.adjacency 3) increased.level) ∧
    ∃ position,
      Relation.ReflTransGen (ScanStep (deleted.adjacency 3) increased.level 3) ⟨2, 1⟩ position ∧
      ScanFinished (deleted.adjacency 3) increased.level 3 position ∧
      cutoff 3 position.level = updatedLevel deleted 0 3 increased.level 3 ∧
      updatedLevel deleted 0 3 increased.level 3 = 2 := by
  have hstart : Relation.ReflTransGen (Examine deleted 0 3)
      ⟨initial, [0, 1]⟩ ⟨initial, [1]⟩ := by
    apply Relation.ReflTransGen.single
    refine ⟨0, [1], rfl, ?_, ?_, ?_, Or.inl ?_⟩
    · simp [updatedLevel, initial]
    · simp [ParentAt, initial]
    · intro other _
      exact ⟨rfl, rfl⟩
    · decide
  have hstate := ((bounded_depth_deletion_correct diamond 0 3
    diamond_undirected diamond_loopless).2 deleted 0 1
    (by unfold DirectedAdjacency.Edge; decide) deletion initial initial_tree).2.2.2
    ⟨increased, [3]⟩ (hstart.tail increase_step)
  have hvertex := hstate.2.2 (3 : Fin 5) (by decide)
  have hprefix : PrefixScanned (deleted.adjacency 3) increased.level 2 1 := by
    refine ⟨by decide, ?_⟩
    intro j neighbor hj hget
    have hjzero : j = 0 := by omega
    subst j
    change some (1 : Fin 5) = some neighbor at hget
    have hneighbor := Option.some.inj hget
    subst neighbor
    decide
  have hscan := hvertex.2 2 1 (by decide) hprefix
  obtain ⟨position, hreach, hfinished⟩ := hscan.1
  refine ⟨hstate.1, hstate.2.1, hvertex.1, position, hreach, hfinished,
    hscan.2 position hreach hfinished, ?_⟩
  simp only [updatedLevel, ite_eq_right (by decide : (3 : Fin 5) ≠ 0)]
  decide

example : ScanStep [1, 2, 2] increased.level 3 ⟨2, 0⟩ ⟨2, 1⟩ ∧
    ScanFinished [1, 2, 2] increased.level 3 ⟨2, 1⟩ := by
  constructor
  · exact ⟨by decide, Or.inl ⟨1, rfl, by decide, rfl⟩⟩
  · exact Or.inr ⟨by decide, 2, rfl, by decide⟩

example : PrefixScanned [1, 2] increased.level 1 2 ∧
    ScanStep [1, 2] increased.level 3 ⟨1, 2⟩ ⟨2, 0⟩ ∧
    ScanFinished [1, 2] increased.level 1 ⟨2, 0⟩ := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩, Or.inl (by decide)⟩
  intro j neighbor hj hget
  interval_cases j <;> simp at hget <;> subst neighbor <;> decide

end CSLibExtTest.ComputerScience.EvenShiloach
