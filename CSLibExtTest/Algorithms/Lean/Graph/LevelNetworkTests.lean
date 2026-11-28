/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.LevelNetwork
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Concrete tests for level networks with integral capacities and real arc flows. -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.LevelNetworkTests

open LevelNetwork DirectedAdjacency
open BreadthFirstSearch (bfs_eq_bfsModel)
open EdmondsKarp (IsPath pathEdges)
open Cslib.Algorithms.Lean.Graph.MaxFlowMinCut (realCap)
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow)
open scoped Int

private def zero {n : ℕ} : Fin n → Fin n → ℝ := fun _ _ => 0

private theorem floorZero {n : ℕ} :
    (fun u v : Fin n => ⌊zero u v - zero v u⌋) = EdmondsKarp.zeroFlow n := by
  funext u v
  simp [zero, EdmondsKarp.zeroFlow]

private theorem zeroFeasible {n : ℕ} (c : Fin n → Fin n → ℕ) (s t : Fin n) :
    IsFeasibleFlow (realCap c) s t zero :=
  ⟨fun _ _ => le_rfl, fun _ _ => Nat.cast_nonneg _, fun _ _ _ => rfl⟩

private theorem capOn {n : ℕ} {c : Fin n → Fin n → ℕ} {s u v : Fin n}
    {f : Fin n → Fin n → ℝ} (h : v ∈ (levelNetwork c s f).1.adjacency u) :
    (levelNetwork c s f).2 u v = realCap c u v - f u v + f v u := ite_eq_left h

private theorem capOff {n : ℕ} {c : Fin n → Fin n → ℕ} {s u v : Fin n}
    {f : Fin n → Fin n → ℝ} (h : v ∉ (levelNetwork c s f).1.adjacency u) :
    (levelNetwork c s f).2 u v = 0 := ite_eq_right h

private def chainCapacity (shortcut : Bool) : Fin 5 → Fin 5 → ℕ
  | 0, 1 => 2
  | 0, 2 => if shortcut then 1 else 0
  | 1, 2 => 3
  | 1, 0 => 4
  | 3, 4 => 5
  | _, _ => 0

-- The old level arc 1 → 2 becomes same-layer when the shortcut 0 → 2 is added.
-- The positive backward arc 1 → 0 and the unreachable arc 3 → 4 are both excluded.
example : (levelNetwork (chainCapacity false) 0 zero).1.adjacency 1 = [2] ∧
    (levelNetwork (chainCapacity true) 0 zero).1.adjacency 0 = [1, 2] ∧
    (levelNetwork (chainCapacity true) 0 zero).1.adjacency 1 = [] ∧
    (levelNetwork (chainCapacity true) 0 zero).1.adjacency 3 = [] := by
  simp only [levelNetwork, floorZero, bfs_eq_bfsModel]
  decide

example : (levelNetwork (chainCapacity false) 0 zero).2 1 2 = 3 ∧
    (levelNetwork (chainCapacity true) 0 zero).2 1 2 = 0 := by
  constructor
  · rw [capOn (by simp only [levelNetwork, floorZero, bfs_eq_bfsModel]; decide)]
    norm_num [realCap, chainCapacity, zero]
  · exact capOff (by simp only [levelNetwork, floorZero, bfs_eq_bfsModel]; decide)

private def antiparallelCap (forward : ℕ) : Fin 2 → Fin 2 → ℕ
  | 0, 1 => forward
  | 1, 0 => 1
  | _, _ => 0

private noncomputable def antiparallelFlow (send : Bool) : Fin 2 → Fin 2 → ℝ
  | 0, 1 => if send then 3 / 4 else 0
  | 1, 0 => 1 / 4
  | _, _ => 0

private theorem floorAntiparallel (send : Bool) :
    (fun u v => ⌊antiparallelFlow send u v - antiparallelFlow send v u⌋) =
      (fun u v => if (u, v) = (if send then (1, 0) else (0, 1)) then -1 else 0) := by
  funext u v
  cases send <;> fin_cases u <;> fin_cases v <;>
    norm_num [antiparallelFlow, Int.floor_eq_iff]

-- Residual capacity comes entirely from cancellation when the original forward capacity is 0.
example : (levelNetwork (antiparallelCap 0) 0 (antiparallelFlow false)).2 0 1 = 1 / 4 := by
  rw [capOn (by simp only [levelNetwork, floorAntiparallel, bfs_eq_bfsModel]; decide)]
  norm_num [realCap, antiparallelCap, antiparallelFlow]

-- When there are antiparallel arcs, forward slack and reverse cancellation add in ℝ.
example : (levelNetwork (antiparallelCap 1) 0 (antiparallelFlow true)).2 0 1 = 1 / 2 := by
  rw [capOn (by simp only [levelNetwork, floorAntiparallel, bfs_eq_bfsModel]; decide)]
  norm_num [realCap, antiparallelCap, antiparallelFlow]

private def diamond : Fin 4 → Fin 4 → ℕ
  | 0, 1 | 0, 2 => 1
  | 1, 3 | 2, 3 => 2
  | _, _ => 0

private def route (right : Bool) : Fin 4 → Fin 4 → ℝ
  | 0, 1 | 1, 3 => 1
  | 0, 2 | 2, 3 => if right then 1 else 0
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

private theorem routeFeasible (right : Bool) :
    IsFeasibleFlow (levelNetwork diamond 0 zero).2 0 3 (route right) := by
  rw [diamondCap]
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    cases right <;> fin_cases u <;> fin_cases v <;> norm_num [route]
  · intro u v
    cases right <;> fin_cases u <;> fin_cases v <;> norm_num [realCap, diamond, route]
  · intro v hs ht
    cases right <;> fin_cases v <;> norm_num [Fin.sum_univ_succ, route] at *

private theorem firstEdge {n : ℕ} {G : DirectedAdjacency (Fin n)} {s t : Fin n}
    {p : List (Fin n)} (hne : s ≠ t) (hp : IsPath G s t p) :
    ∃ v, (s, v) ∈ pathEdges p ∧ G.Edge s v := by
  rcases p with _ | ⟨u, _ | ⟨v, rest⟩⟩
  · exact (hp.1.ne_nil rfl).elim
  · exact (hne (hp.1.head_eq.symm.trans hp.1.getLast_eq)).elim
  · have hu : u = s := hp.1.head_eq
    subst u
    exact ⟨v, by simp [pathEdges], (List.isChain_cons_cons.mp hp.1.isChain).1⟩

private theorem rightPath : IsPath (levelNetwork diamond 0 zero).1 0 3 [0, 2, 3] := by
  refine ⟨⟨?_, by decide, rfl, rfl⟩, by decide⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, DirectedAdjacency.Edge,
    diamondEdge]
  decide

-- Routing a unit along just the first branch is feasible but leaves the second path unsaturated.
example : IsFeasibleFlow (levelNetwork diamond 0 zero).2 0 3 (route false) ∧
    ¬ IsBlocking diamond 0 3 zero (route false) := by
  refine ⟨routeFeasible false, ?_⟩
  intro h
  obtain ⟨e, he, hs⟩ := h.2.2 _ rightPath
  simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> norm_num [diamondCap, realCap, diamond, route] at hs

-- Routing a unit along both branches saturates a first arc on every path, not all arcs.
example : IsBlocking diamond 0 3 zero (route true) := by
  refine ⟨zeroFeasible diamond 0 3, routeFeasible true, ?_⟩
  intro p hp
  obtain ⟨v, hmem, hv⟩ := firstEdge (by decide) hp
  refine ⟨(0, v), hmem, ?_⟩
  rw [diamondCap]
  change v ∈ (levelNetwork diamond 0 zero).1.adjacency 0 at hv
  have hpos := (diamondEdge 0 v).mp hv
  fin_cases v <;> norm_num [diamond, realCap, route] at *

-- Taking the entire capacity matrix saturates every arc but is not conserved at vertex 1.
example : ¬ IsBlocking diamond 0 3 zero (realCap diamond) := by
  intro h
  have hcons := h.2.1.2.2 1 (by decide) (by decide)
  norm_num [Fin.sum_univ_succ, realCap, diamond] at hcons

-- Client use: a blocking flow must saturate an actual edge of the specified right-hand path.
example {g : Fin 4 → Fin 4 → ℝ} (h : IsBlocking diamond 0 3 zero g) :
    g 0 2 = 1 ∨ g 2 3 = 2 := by
  obtain ⟨e, he, hs⟩ := h.2.2 _ rightPath
  simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · left
    simpa [diamondCap, realCap, diamond] using hs
  · right
    simpa [diamondCap, realCap, diamond] using hs

private def empty : Fin 2 → Fin 2 → ℕ := fun _ _ => 0

private theorem emptyAdjacency (u : Fin 2) : (levelNetwork empty 0 zero).1.adjacency u = [] := by
  simp only [levelNetwork, floorZero, bfs_eq_bfsModel]
  fin_cases u <;> decide

private theorem noPath (p : List (Fin 2)) : ¬ IsPath (levelNetwork empty 0 zero).1 0 1 p := by
  intro hp
  obtain ⟨v, _, hv⟩ := firstEdge (by decide) hp
  simp [DirectedAdjacency.Edge, emptyAdjacency] at hv

-- With distinct terminals and no s–t path, zero is blocking.
example : IsBlocking empty 0 1 zero zero := by
  refine ⟨zeroFeasible empty 0 1, ⟨fun _ _ => le_rfl, ?_, fun _ _ _ => rfl⟩,
    fun p hp => (noPath p hp).elim⟩
  intro u v
  rw [capOff (by simp [emptyAdjacency])]
  exact le_rfl

-- The singleton path at equal terminals contains no edge to saturate.
example (g : Fin 2 → Fin 2 → ℝ) : ¬ IsBlocking empty 0 0 zero g := by
  intro h
  have hp : IsPath (levelNetwork empty 0 zero).1 0 0 [0] :=
    ⟨List.isChainFromTo_singleton, List.nodup_singleton _⟩
  obtain ⟨e, he, _⟩ := h.2.2 _ hp
  simp [pathEdges] at he

end Cslib.Algorithms.Lean.LevelNetworkTests
