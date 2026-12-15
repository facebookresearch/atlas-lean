/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.DinitzPhase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regression checks for the Dinitz phase lemma

On the diamond network `0 → 1 → 3`, `0 → 2 → 3` with unit capacities out of the source, the sink
is at residual distance `2` for the zero flow, and the unit flow along both branches is a
blocking flow of the level network. Augmenting by it saturates both arcs out of the source, so
the sink becomes unreachable: its residual distance is `⊤`, as the phase lemma allows. A second
check shows the cancellation of antiparallel flow, and a third the phase count on four vertices.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DinitzPhaseTests

open LevelNetwork DirectedAdjacency
open BreadthFirstSearch (bfs bfs_eq_bfsModel)
open EdmondsKarp (IsPath pathEdges)
open Cslib.Algorithms.Lean.Graph.MaxFlowMinCut (realCap)
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow)
open scoped Int

private def zero {n : ℕ} : Fin n → Fin n → ℝ := fun _ _ => 0

private theorem floorZero {n : ℕ} :
    (fun u v : Fin n => ⌊zero u v - zero v u⌋) = EdmondsKarp.zeroFlow n := by
  funext u v
  simp [zero, EdmondsKarp.zeroFlow]

private theorem capOn {n : ℕ} {c : Fin n → Fin n → ℕ} {s u v : Fin n}
    {f : Fin n → Fin n → ℝ} (h : v ∈ (levelNetwork c s f).1.adjacency u) :
    (levelNetwork c s f).2 u v = realCap c u v - f u v + f v u := ite_eq_left h

private theorem capOff {n : ℕ} {c : Fin n → Fin n → ℕ} {s u v : Fin n}
    {f : Fin n → Fin n → ℝ} (h : v ∉ (levelNetwork c s f).1.adjacency u) :
    (levelNetwork c s f).2 u v = 0 := ite_eq_right h

private def diamond : Fin 4 → Fin 4 → ℕ
  | 0, 1 | 0, 2 => 1
  | 1, 3 | 2, 3 => 2
  | _, _ => 0

-- One unit along each branch.
private def route : Fin 4 → Fin 4 → ℝ
  | 0, 1 | 1, 3 | 0, 2 | 2, 3 => 1
  | _, _ => 0

private theorem diamondEdge (u v : Fin 4) :
    v ∈ (levelNetwork diamond 0 zero).1.adjacency u ↔ 0 < diamond u v := by
  simp only [levelNetwork, floorZero, bfs_eq_bfsModel]
  fin_cases u <;> fin_cases v <;> decide

private theorem diamondCap : (levelNetwork diamond 0 zero).2 = realCap diamond := by
  funext u v
  by_cases h : v ∈ (levelNetwork diamond 0 zero).1.adjacency u
  · simp [capOn h, zero]
  · rw [capOff h, realCap, Nat.eq_zero_of_not_pos (mt (diamondEdge u v).2 h), Nat.cast_zero]

private theorem diamondPaths {p : List (Fin 4)}
    (hp : IsPath (levelNetwork diamond 0 zero).1 0 3 p) :
    p = [0, 1, 3] ∨ p = [0, 2, 3] := by
  rcases p with _ | ⟨u, tail⟩
  · exact (hp.1.ne_nil rfl).elim
  have hu : u = 0 := hp.1.head_eq
  subst u
  rcases tail with _ | ⟨v, tail⟩
  · exact ((by decide : (0 : Fin 4) ≠ 3) hp.1.getLast_eq).elim
  obtain ⟨e₀, htail⟩ := List.isChain_cons_cons.mp hp.1.isChain
  have hv := (by decide : ∀ v : Fin 4, 0 < diamond 0 v → v = 1 ∨ v = 2) v
    ((diamondEdge 0 v).mp e₀)
  rcases tail with _ | ⟨w, tail⟩
  · have ht : v = 3 := hp.1.getLast_eq
    subst v
    exact ((by decide : ¬ ((3 : Fin 4) = 1 ∨ (3 : Fin 4) = 2)) hv).elim
  obtain ⟨e₁, htail⟩ := List.isChain_cons_cons.mp htail
  have hw := (by decide : ∀ v w : Fin 4, v = 1 ∨ v = 2 → 0 < diamond v w → w = 3)
    v w hv ((diamondEdge v w).mp e₁)
  subst w
  rcases tail with _ | ⟨x, tail⟩
  · rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have e₂ := (List.isChain_cons_cons.mp htail).1
    exact ((by decide : ∀ x : Fin 4, ¬ 0 < diamond 3 x) x ((diamondEdge 3 x).mp e₂)).elim

private theorem routeBlocking : IsBlocking diamond 0 3 zero route := by
  refine ⟨⟨fun _ _ => le_rfl, fun _ _ => Nat.cast_nonneg _, fun _ _ _ => rfl⟩, ?_, ?_⟩
  · rw [diamondCap]
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      fin_cases u <;> fin_cases v <;> norm_num [route]
    · intro u v
      fin_cases u <;> fin_cases v <;> norm_num [realCap, diamond, route]
    · intro v hs ht
      fin_cases v <;> norm_num [Fin.sum_univ_succ, route] at *
  · intro p hp
    rcases diamondPaths hp with rfl | rfl
    · exact ⟨(0, 1), by decide, by norm_num [diamondCap, realCap, diamond, route]⟩
    · exact ⟨(0, 2), by decide, by norm_num [diamondCap, realCap, diamond, route]⟩

-- The net flow of the augmented flow `route`, as integers.
private def netRoute : Fin 4 → Fin 4 → ℤ
  | 0, 1 | 1, 3 | 0, 2 | 2, 3 => 1
  | 1, 0 | 3, 1 | 2, 0 | 3, 2 => -1
  | _, _ => 0

private theorem floorAugment :
    (fun u v : Fin 4 => ⌊augment zero route u v - augment zero route v u⌋) = netRoute := by
  funext u v
  fin_cases u <;> fin_cases v <;> norm_num [augment, zero, route, netRoute]

-- For the zero flow the sink is at residual distance 2.
example : residualDistance diamond 0 zero 3 = 2 := by
  have h : (bfs (EdmondsKarp.residualGraph diamond fun u w => ⌊zero u w - zero w u⌋)
      0).distance 3 = some 2 := by
    rw [floorZero, bfs_eq_bfsModel]
    decide
  simp only [residualDistance, h]
  rfl

-- After augmenting by the blocking flow, both arcs out of the source are saturated.
example : residualDistance diamond 0 (augment zero route) 3 = ⊤ := by
  have h : (bfs (EdmondsKarp.residualGraph diamond fun u w =>
      ⌊augment zero route u w - augment zero route w u⌋) 0).distance 3 = none := by
    rw [floorAugment, bfs_eq_bfsModel]
    decide
  simp only [residualDistance, h]

-- The phase lemma applies to this blocking flow.
example : residualDistance diamond 0 zero 3 < residualDistance diamond 0 (augment zero route) 3 :=
  (residualDistance_lt_augment diamond 0 3).1 zero route routeBlocking (by
    have h : (bfs (EdmondsKarp.residualGraph diamond fun u w => ⌊zero u w - zero w u⌋)
        0).distance 3 = some 2 := by
      rw [floorZero, bfs_eq_bfsModel]
      decide
    simp only [residualDistance, h]
    exact ENat.natCast_ne_top 2)

-- Augmentation cancels antiparallel flow: `3/4` forward against `1/4` back nets to `1/2`.
private noncomputable def antiparallel : Fin 2 → Fin 2 → ℝ
  | 0, 1 => 3 / 4
  | 1, 0 => 1 / 4
  | _, _ => 0

example : augment antiparallel zero 0 1 = 1 / 2 ∧ augment antiparallel zero 1 0 = 0 := by
  constructor <;> norm_num [augment, antiparallel, zero]

-- On four vertices, at most three phases occur while the sink stays reachable.
example (T : ℕ) (flows blockings : ℕ → Fin 4 → Fin 4 → ℝ)
    (h : ∀ k < T, IsBlocking diamond 0 3 (flows k) (blockings k) ∧
      residualDistance diamond 0 (flows k) 3 ≠ ⊤ ∧
      flows (k + 1) = augment (flows k) (blockings k)) :
    T ≤ 3 :=
  ((residualDistance_lt_augment diamond 0 3).2 T flows blockings h).2

end Cslib.Algorithms.Lean.DinitzPhaseTests
