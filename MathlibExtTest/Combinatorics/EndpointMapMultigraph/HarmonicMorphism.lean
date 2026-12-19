/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.EndpointMapMultigraph.HarmonicMorphism
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open EndpointMapMultigraph EndpointMapMultigraph.FiniteMultigraph.Harmonic Finset

private abbrev graph {n m : ℕ} (p q : Fin m → Fin n) : FiniteMultigraph where
  Vertex := Fin n
  Edge := Fin m
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ := p
  end₂ := q

private abbrev path := graph (n := 3) ![0, 1] ![1, 2]
private abbrev banana (n : ℕ) := graph (n := 2) (m := n) (fun _ => 0) (fun _ => 1)
private abbrev segment := banana 1
private theorem banana_loop (n : ℕ) : Loopless (banana n) := fun _ => (by decide : (0 : Fin 2) ≠ 1)
private theorem banana_conn (n : ℕ) (hn : 0 < n) :
    (underlyingGraph (banana n).end₁ (banana n).end₂).Preconnected := by
  intro x y; by_cases eq : x = y; · exact eq ▸ SimpleGraph.Reachable.refl _
  apply SimpleGraph.Adj.reachable; apply (underlyingGraph_adj ..).mpr; refine ⟨eq, ⟨0, hn⟩, ?_⟩
  change (0 = x ∧ 1 = y) ∨ (0 = y ∧ 1 = x)
  exact (by decide : ∀ i j : Fin 2, i ≠ j → (0 = i ∧ 1 = j) ∨ (0 = j ∧ 1 = i)) x y eq

-- The one-sheet identity has no ramification.
private def ident : Morphism segment segment := ⟨id, some, fun _ => Or.inl ⟨rfl, rfl⟩⟩
example : check ident = true ∧ mapDegree ident = 1 ∧ (∀ x, ramification ident x = 0) := by
  decide +kernel

-- Fold both edges over one interval. The center has twice the local multiplicity of
-- either leaf; there are no vertical edges. An ordinary local isomorphism would have m = 1.
private def fold : Morphism path segment := ⟨![0, 1, 0], fun _ => some 0, by decide +kernel⟩
example : check fold = true ∧ mapDegree fold = 2 ∧ horizontal fold 1 = 2 ∧
    ramification fold 1 = 2 ∧ ramification fold 0 = 0 := by decide +kernel
example : canonical path = pull fold (canonical segment) + ramification fold :=
  riemann_hurwitz fold ((check_spec fold).mp (by decide +kernel))

-- Now collapse the first edge to 0 and map the other edge onto the interval.
-- The vertical leaf contributes −1, its neighbor +1: the total is zero, not −2.
private def collapse : Morphism path segment := ⟨![0, 0, 1], ![none, some 0], by
    intro e; fin_cases e <;> first | rfl | exact Or.inl ⟨rfl, rfl⟩⟩
example : check collapse = true ∧ mapDegree collapse = 1 ∧ countAt collapse 1 none = 1 ∧
    ramification collapse 0 = -1 ∧ ramification collapse 1 = 1 ∧
    total path (ramification collapse) = 0 := by decide +kernel

-- Parallel target edge IDs must have equal lift counts. Sending all four source
-- edges to target edge 0 fails, even though all horizontal edges have the same neighbor.
private def bad : Morphism (banana 4) (banana 2) := ⟨id, fun _ => some 0, by decide +kernel⟩
example : check bad = false ∧ countAt bad 0 (some 0) = 4 ∧ countAt bad 0 (some 1) = 0 := by
  decide +kernel
private def double : Morphism (banana 4) (banana 2) :=
  ⟨id, ![some 0, some 1, some 0, some 1], by
    intro e; fin_cases e <;> exact Or.inl ⟨rfl, rfl⟩⟩
private theorem double_harm : IsHarmonic double := (check_spec double).mp (by decide +kernel)
example : genus (banana 4) = 3 ∧ genus (banana 2) = 1 ∧ mapDegree double = 2 ∧
    total (banana 4) (ramification double) = 4 := by decide +kernel

-- This example uses a nonzero Jacobian class, not just the zero divisor: on the
-- two-edge banana a principal divisor has even coefficient at vertex 0.
private def D : Divisor (banana 2) := ![1, -1]
private def z := classOf (banana_loop 2) D (by decide +kernel)
private theorem nonzero : z ≠ 0 := by
  intro h; obtain ⟨f, eq⟩ := (class_eq_zero_iff (banana_loop 2) D _).mp h
  have e := congrFun eq 0; rw [lap_apply] at e
  have left : (star (banana 2) 0) = univ := by decide +kernel
  rw [left, Fin.sum_univ_two] at e
  change (f 0 - f 1) + (f 0 - f 1) = 1 at e; omega
example :
    pullJac double (banana_loop 4) (banana_loop 2) double_harm (banana_conn 2 (by decide)) z ≠ 0 :=
  fun h => nonzero ((pullJac_injective double (banana_loop 4) (banana_loop 2) double_harm
    (banana_conn 4 (by decide)) (banana_conn 2 (by decide)) (by decide +kernel))
    (h.trans (map_zero _).symm))
example : pushJac double (banana_loop 4) (banana_loop 2) double_harm
    (pullJac double (banana_loop 4) (banana_loop 2) double_harm (banana_conn 2 (by decide)) z) =
    (2 : ℤ) • z := jacobian_push_pull double _ _ _ _ _

-- The image is one component of a disconnected target. Although the map is harmonic
-- and has positive degree, pulling back a degree-zero divisor need not preserve degree.
private abbrev disjointTarget := graph (n := 3) (m := 1) (fun _ => 0) (fun _ => 1)
private def includeSegment : Morphism segment disjointTarget :=
  ⟨![0, 1], fun _ => some 0, fun _ => Or.inl ⟨rfl, rfl⟩⟩
private def acrossComponents : Divisor disjointTarget := ![1, 0, -1]
example : check includeSegment = true ∧ mapDegree includeSegment = 1 ∧
    overVertex includeSegment 2 = 0 ∧ total disjointTarget acrossComponents = 0 ∧
    total segment (pull includeSegment acrossComponents) = 1 := by decide +kernel
