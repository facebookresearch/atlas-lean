/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.EpidemicQuasimetric

/-!
# Tests for the epidemic quasimetric

Witnesses for the definitions of `Domains.Biology.Epidemiology.EpidemicQuasimetric`:

* on the graph with two vertices joined by an edge, the distance is `1`, each ball of radius `1`
  contains the edge, the epidemic quasimetric is `2`, and the discrepancy is `2`
  (`R_eff = 1`, `d = 1`);
* on the graph with three vertices and the single edge `1 — 2`, the balls about the isolated
  vertex `0` contain no edge of the other component, however large the radius;
* in the complete graph with a pendant vertex, the pendant vertex is adjacent to `some 0` and to
  no other vertex.
-/

open Matrix SimpleGraph

namespace DomainsTest.Biology.Epidemiology.EpidemicQuasimetric

open Domains.Biology.Epidemiology.EpidemicQuasimetric

/-- The graph with two vertices joined by an edge. -/
abbrev K2 : SimpleGraph (Fin 2) := ⊤

theorem edgeFinset_K2 : K2.edgeFinset = {s(0, 1)} := by decide

theorem dist_K2 : K2.dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.2 (by decide)

theorem ballEdgeCount_K2 (x : Fin 2) : ballEdgeCount K2 x 1 = 1 := by
  have hd : ∀ v, K2.edist x v ≤ 1 := by
    intro v
    by_cases h : x = v
    · simp [h]
    · exact (SimpleGraph.edist_eq_one_iff_adj.2 (by simpa using h)).le
  rw [ballEdgeCount, edgeFinset_K2, Finset.filter_singleton]
  simp [hd]

example : epidemicDist K2 0 1 = 2 := by
  simp [epidemicDist, dist_K2, ballEdgeCount_K2]

/-- The epidemic quasimetric is symmetric. -/
example : epidemicDist K2 1 0 = epidemicDist K2 0 1 := epidemicDist_comm K2 1 0

/-- The epidemic quasimetric is positive on distinct vertices of a component. -/
example : 0 < epidemicDist K2 0 1 :=
  epidemicDist_pos K2 (SimpleGraph.Adj.reachable (by decide)) (by decide)

theorem lapMatrix_mulVec_K2 :
    K2.lapMatrix ℝ *ᵥ ![1, 0] = Pi.single 0 1 - Pi.single 1 1 := by
  ext i
  fin_cases i <;>
    simp [lapMatrix, degMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- On two vertices joined by an edge, `R_eff = 1`, `d = 1` and `ε = 2`, so `δ = 2`. -/
example : discrepancy K2 0 1 = 2 := by
  have h := EndpointMapMultigraph.effectiveResistance_eq_sub_of_laplacian_mulVec
    (fun d : K2.Dart => d.fst) (fun d => d.snd) (w := fun _ => (1 / 2 : ℝ))
    (fun _ => by norm_num) (s := 0) (t := 1) (by decide) (v := ![1, 0])
    (by rw [EndpointMapMultigraph.laplacian_dart_eq_lapMatrix]; exact lapMatrix_mulVec_K2)
  have hR : K2.effectiveResistance 0 1 = 1 := by
    unfold SimpleGraph.effectiveResistance
    rw [h.1]
    simp
  have hε : epidemicDist K2 0 1 = 2 := by
    simp [epidemicDist, dist_K2, ballEdgeCount_K2]
  simp [discrepancy, hR, hε, dist_K2]

/-- Three vertices and the single edge `1 — 2`. -/
abbrev H : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(1, 2)}

theorem not_adj_H_zero (w : Fin 3) : ¬ H.Adj 0 w := by
  fin_cases w <;> simp [SimpleGraph.fromEdgeSet_adj]

theorem not_reachable_H {v : Fin 3} (hv : v ≠ 0) : ¬ H.Reachable 0 v := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hv rfl
  | cons h _ => exact not_adj_H_zero _ h

/-- The balls about the isolated vertex `0` contain no edge of the other component, however
large the radius. -/
example (r : ℕ) : ballEdgeCount H 0 r = 0 := by
  refine ballEdgeCount_eq_zero H fun e he => ?_
  rw [SimpleGraph.edgeSet_fromEdgeSet] at he
  have h12 : e = s(1, 2) := he.1
  subst h12
  refine ⟨1, by simp, ?_⟩
  rw [SimpleGraph.edist_eq_top_of_not_reachable (not_reachable_H (by decide))]
  exact ENat.natCast_lt_top r

/-- The pendant vertex is adjacent to `some 0` and to no other vertex. -/
example : (completeWithPendant 2).Adj none (some 0) := by
  simp [completeWithPendant]

example : ¬ (completeWithPendant 2).Adj none (some 1) := by
  simp [completeWithPendant]

example : (completeWithPendant 2).Adj (some 1) (some 2) := by
  simp [completeWithPendant]

end DomainsTest.Biology.Epidemiology.EpidemicQuasimetric
