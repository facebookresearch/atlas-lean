/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.RegularGraphCooperation
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.NormNum

/-!
# Tests for weak selection for cooperation from any configuration on regular graphs

* On the cycle on five vertices, connected and regular of degree `2`, a single cooperator has the
  critical ratio `(5 - 2) / (5/2 - 2) = 6`. Under death-birth updating with `c = 1`, a single
  cooperator is favoured for `b = 7`, and its fixation probability falls below `1/5` for small
  `w > 0` when `b = 5`. Under birth-death updating with `b = 7` and `c = 1`, two adjacent
  cooperators are not favoured. The three defectors left by two adjacent cooperators, as a set of
  cooperators, have the same critical ratio as those two.
* On the complete graph on two vertices, connected and regular of degree `1`, a single cooperator
  has the critical ratio `∞`, and death-birth updating does not favour it, for `b = 2` and `c = 1`.
* On the cycle on nine vertices, `N = 9 > 4k = 8`, so a single cooperator has a finite critical
  ratio within `2·2·3 / (9 - 8) = 12` of `2`.
* On the cycle on five vertices given by the adjacency lists `[x + 1, x - 1]`, the computation
  `criticalRatioAlg` returns the critical ratio of two adjacent cooperators and reads
  `5 · (2 + 2²) = 30` list entries.
-/

namespace DomainsTest.Biology.Ecology.RegularGraphCooperation

open Filter Topology Finset Domains.Biology.Ecology.RegularGraphCooperation
open Domains.Biology.Ecology.BdDbMoran (fixationProbFrom)

private theorem c5_connected : (SimpleGraph.cycleGraph 5).Connected :=
  SimpleGraph.connected_cycleGraph_add_one

private theorem c5_regular : (SimpleGraph.cycleGraph 5).IsRegularOfDegree 2 :=
  fun _ => SimpleGraph.cycleGraph_degree_three_le

private theorem c5_single (x : Fin 5) :
    criticalRatio (SimpleGraph.cycleGraph 5) 2 {x} = ENNReal.ofReal 6 := by
  obtain ⟨-, -, -, -, h, -⟩ := weak_selection_cooperation_regular_graph c5_connected 2
    (by norm_num) c5_regular 2 1 one_pos one_lt_two
  rw [h x]
  norm_num

-- A single cooperator on the cycle on five vertices is favoured when `b/c = 7 > 6`,
example : ∀ᶠ w in 𝓝[>] (0 : ℝ),
    (1 : ℝ) / 5 < fixationProbFrom (dbGameMatrix (SimpleGraph.cycleGraph 5) 7 1 w) {0} := by
  obtain ⟨-, -, hdb, -⟩ := weak_selection_cooperation_regular_graph c5_connected 2
    (by norm_num) c5_regular 7 1 one_pos (by norm_num)
  have h := (hdb {0} (singleton_nonempty 0) (by decide)).2.1 (by
    rw [c5_single, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num)
  simpa using h

-- and loses when `b/c = 5 < 6`.
example : ∀ᶠ w in 𝓝[>] (0 : ℝ),
    fixationProbFrom (dbGameMatrix (SimpleGraph.cycleGraph 5) 5 1 w) {0} < (1 : ℝ) / 5 := by
  obtain ⟨-, -, hdb, -⟩ := weak_selection_cooperation_regular_graph c5_connected 2
    (by norm_num) c5_regular 5 1 one_pos (by norm_num)
  have h := (hdb {0} (singleton_nonempty 0) (by decide)).2.2.2 le_rfl (by
    rw [c5_single, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num)
  simpa using h

-- Birth-death updating does not favour two adjacent cooperators.
example : ¬ ∀ᶠ w in 𝓝[>] (0 : ℝ),
    (2 : ℝ) / 5 < fixationProbFrom (bdGameMatrix (SimpleGraph.cycleGraph 5) 7 1 w) {0, 1} := by
  obtain ⟨⟨hbd, -⟩, -⟩ := weak_selection_cooperation_regular_graph c5_connected 2
    (by norm_num) c5_regular 7 1 one_pos (by norm_num)
  simpa [show ({0, 1} : Finset (Fin 5)).card = 2 from rfl] using hbd {0, 1}

-- Two adjacent cooperators and the three remaining vertices have the same critical ratio.
example : criticalRatio (SimpleGraph.cycleGraph 5) 2 {2, 3, 4} =
    criticalRatio (SimpleGraph.cycleGraph 5) 2 {0, 1} := by
  obtain ⟨-, -, -, hc, -⟩ := weak_selection_cooperation_regular_graph c5_connected 2
    (by norm_num) c5_regular 2 1 one_pos one_lt_two
  rw [← hc {0, 1}]
  congr 1

-- On the complete graph on two vertices, of degree `1`, a single cooperator is not favoured.
example : ¬ ∀ᶠ w in 𝓝[>] (0 : ℝ),
    (1 : ℝ) / 2 < fixationProbFrom (dbGameMatrix (⊤ : SimpleGraph (Fin 2)) 2 1 w) {0} := by
  obtain ⟨-, -, hdb, -, hsingle, -⟩ := weak_selection_cooperation_regular_graph
    (V := Fin 2) SimpleGraph.connected_top 1 le_rfl
    (fun v => by simp) 2 1 one_pos one_lt_two
  have hx : criticalRatio (⊤ : SimpleGraph (Fin 2)) 1 {0} = ⊤ := by
    rw [hsingle 0]
    simp
  simpa using (hdb {0} (singleton_nonempty 0) (by decide)).2.2.1
    (by rw [hx]; exact ENNReal.ofReal_lt_top)

-- On the cycle on nine vertices a single cooperator has a critical ratio within `12` of `2`.
example : criticalRatio (SimpleGraph.cycleGraph 9) 2 {0} ≠ ⊤ ∧
    |(criticalRatio (SimpleGraph.cycleGraph 9) 2 {0}).toReal - 2| ≤ 12 := by
  have h := (criticalRatio_uniform_limit 2 (by norm_num)).1 (Fin 9) (SimpleGraph.cycleGraph 9)
    (fun _ => SimpleGraph.cycleGraph_degree_three_le) (by simp) {0} (singleton_nonempty 0)
    (by decide)
  norm_num at h
  exact h

-- The computation on adjacency lists returns the critical ratio and reads `30` entries.
example : (criticalRatioAlg 2 (fun x : Fin 5 => [x + 1, x - 1])
      (fun x => decide (x ∈ ({0, 1} : Finset (Fin 5))))).ret =
      criticalRatio (SimpleGraph.cycleGraph 5) 2 {0, 1} ∧
    (criticalRatioAlg 2 (fun x : Fin 5 => [x + 1, x - 1])
      (fun x => decide (x ∈ ({0, 1} : Finset (Fin 5))))).time = 30 := by
  obtain ⟨h1, h2⟩ := criticalRatioAlg_spec (SimpleGraph.cycleGraph 5) c5_regular
    (fun x : Fin 5 => [x + 1, x - 1]) (by decide) (by decide)
    (fun x => decide (x ∈ ({0, 1} : Finset (Fin 5))))
  refine ⟨h1.trans ?_, h2⟩
  congr 1

end DomainsTest.Biology.Ecology.RegularGraphCooperation
