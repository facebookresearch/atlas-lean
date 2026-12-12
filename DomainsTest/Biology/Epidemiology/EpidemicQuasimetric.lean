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
  contains the edge, the epidemic quasimetric is `2`, and so is the discrepancy
  (`R_eff = 1`, `d = 1`);
* in the complete graph with a pendant vertex, the pendant vertex is adjacent to `some 0` and to
  no other vertex.
-/

namespace DomainsTest.Biology.Epidemiology.EpidemicQuasimetric

open Domains.Biology.Epidemiology.EpidemicQuasimetric

/-- The graph with two vertices joined by an edge. -/
abbrev K2 : SimpleGraph (Fin 2) := ⊤

example : K2.dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.2 (by decide)

example : ballEdgeCount K2 0 1 = 1 := by
  have hd : ∀ v, K2.dist 0 v ≤ 1 := by
    intro v
    fin_cases v
    · simp
    · exact (SimpleGraph.dist_eq_one_iff_adj.2 (by decide : K2.Adj 0 1)).le
  have he : K2.edgeFinset = {s(0, 1)} := by decide
  simp [ballEdgeCount, he, hd]

example : epidemicDist K2 0 1 = 2 := by
  have hd : K2.dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.2 (by decide)
  have he : K2.edgeFinset = {s(0, 1)} := by decide
  have h0 : ballEdgeCount K2 0 1 = 1 := by
    have hd0 : ∀ v, K2.dist 0 v ≤ 1 := by
      intro v
      fin_cases v
      · simp
      · exact hd.le
    simp [ballEdgeCount, he, hd0]
  have h1 : ballEdgeCount K2 1 1 = 1 := by
    have hd1 : ∀ v, K2.dist 1 v ≤ 1 := by
      intro v
      fin_cases v
      · rw [SimpleGraph.dist_comm]; exact hd.le
      · simp
    simp [ballEdgeCount, he, hd1]
  simp [epidemicDist, hd, h0, h1]

/-- The epidemic quasimetric is symmetric. -/
example : epidemicDist K2 1 0 = epidemicDist K2 0 1 := epidemicDist_comm K2 1 0

/-- The pendant vertex is adjacent to `some 0` and to no other vertex. -/
example : (completeWithPendant 2).Adj none (some 0) := by
  simp [completeWithPendant]

example : ¬ (completeWithPendant 2).Adj none (some 1) := by
  simp [completeWithPendant]

example : (completeWithPendant 2).Adj (some 1) (some 2) := by
  simp [completeWithPendant]

end DomainsTest.Biology.Epidemiology.EpidemicQuasimetric
