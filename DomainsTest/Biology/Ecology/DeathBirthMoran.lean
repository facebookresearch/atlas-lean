/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DeathBirthMoran
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the death-Birth Moran process on a weighted graph

* The two-vertex graph with an edge of weight `1` each way. From a single mutant, the vacancy at
  the mutant's vertex is filled by the resident and the vacancy at the other vertex by the mutant,
  so each transition has probability `1/2` and a single mutant reaches fixation with probability
  `1/2`, for every `r > 0`. Its average out-degree is `1`, so the out-degree bound
  `d r / (d r + d + r - 1)` is `1/2` for every `r > 1`: the bound is attained.
* The directed cycle `0 → 1 → 2 → 0` with weight `1` on each edge: it is strongly connected
  (irreducible) with average out-degree `1`, so a single mutant reaches fixation with probability
  at most `1/2`.

Source: J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Limits on amplifiers of
natural selection under death-Birth updating", PLoS Comput. Biol. 16 (2020) e1007494, Lemma 1.
-/

namespace DomainsTest.Biology.Ecology.DeathBirthMoran

open Finset Domains.Biology.Ecology.DeathBirthMoran

/-! ### The two-vertex graph -/

-- The two-vertex graph with an edge of weight `1` each way.
private noncomputable def edge : Matrix (Fin 2) (Fin 2) ℝ := fun u v => if u = v then 0 else 1

private theorem edge_nonneg (u v : Fin 2) : 0 ≤ edge u v := by
  unfold edge
  split_ifs <;> norm_num

private theorem edge_loop (v : Fin 2) : edge v v = 0 := by
  simp [edge]

private theorem edge_isIrreducible : edge.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos edge_nonneg]
  intro i j
  by_cases hij : i = j
  · refine ⟨2, by norm_num, ?_⟩
    subst hij
    fin_cases i <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, edge]
  · exact ⟨1, by norm_num, by simp [edge, hij]⟩

private theorem edge_in (v : Fin 2) : ∃ u, 0 < edge u v :=
  exists_pos_of_isIrreducible edge_isIrreducible v

private theorem averageOutDegree_edge : averageOutDegree edge = 1 := by
  have h (u : Fin 2) : #{v | 0 < edge u v} = 1 := by
    rw [Finset.filter_congr fun v _ => show 0 < edge u v ↔ u ≠ v by
      by_cases huv : u = v <;> simp [edge, huv]]
    simp [Finset.filter_ne]
  simp [averageOutDegree, h]

-- From `{0}`, the mutants are lost with probability `1/2`.
example (r : ℝ) : transitionMatrix edge r {0} ∅ = 1 / 2 := by
  simp [transitionMatrix, Fin.sum_univ_two, edge, fitness, replace]

-- From `{0}`, the mutants reach fixation with probability `1/2`.
example {r : ℝ} (hr : 0 < r) : transitionMatrix edge r {0} univ = 1 / 2 := by
  have h : (insert 1 {0} : Finset (Fin 2)) = univ := by decide
  have h' : (∅ : Finset (Fin 2)) ≠ univ := by decide
  simp [transitionMatrix, Fin.sum_univ_two, edge, fitness, replace, h, h', hr.ne']

-- A single mutant reaches fixation with probability `1/2`, wherever it starts.
private theorem fixationProbFrom_edge_singleton {r : ℝ} (hr : 0 < r) (v : Fin 2) :
    fixationProbFrom edge r {v} = 1 / 2 := by
  have h01 : (insert 1 {0} : Finset (Fin 2)) = univ := by decide
  have h10 : (insert 0 {1} : Finset (Fin 2)) = univ := by decide
  rw [fixationProbFrom_eq_sum edge_nonneg hr edge_in, sum_transitionMatrix_mul]
  fin_cases v <;>
    simp [Fin.sum_univ_two, edge, fitness, replace, h01, h10, hr.ne',
      fixationProbFrom_empty edge_nonneg hr edge_in, fixationProbFrom_univ edge_nonneg hr edge_in]

private theorem fixationProb_edge {r : ℝ} (hr : 0 < r) : fixationProb edge r = 1 / 2 := by
  simp [fixationProb, fixationProbFrom_edge_singleton hr]

-- The out-degree bound is attained on the two-vertex graph, for every `r > 1`.
example {r : ℝ} (hr : 1 < r) :
    fixationProb edge r =
      averageOutDegree edge * r / (averageOutDegree edge * r + averageOutDegree edge + r - 1) := by
  rw [fixationProb_edge (by linarith), averageOutDegree_edge,
    eq_div_iff (by linarith : (0 : ℝ) < 1 * r + 1 + r - 1).ne']
  ring

-- The theorem applies to the two-vertex graph: its `r`-uniform bound is `1/2`.
example {r : ℝ} (hr : 1 < r) : fixationProb edge r ≤ 1 / 2 := by
  have h := (fixationProb_le_averageOutDegree edge edge_isIrreducible edge_loop hr).2.2.1
  rw [averageOutDegree_edge] at h
  norm_num at h
  exact h

/-! ### The directed three-cycle -/

-- The directed cycle `0 → 1 → 2 → 0`, with weight `1` on each edge.
private noncomputable def cycle : Matrix (Fin 3) (Fin 3) ℝ := fun u v => if v = u + 1 then 1 else 0

private theorem cycle_nonneg (u v : Fin 3) : 0 ≤ cycle u v := by
  unfold cycle
  split_ifs <;> norm_num

private theorem cycle_loop (v : Fin 3) : cycle v v = 0 := by
  fin_cases v <;> simp [cycle]

private theorem cycle_isIrreducible : cycle.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos cycle_nonneg]
  intro i j
  fin_cases i <;> fin_cases j <;>
    first
    | (refine ⟨1, by norm_num, ?_⟩; simp [cycle]; done)
    | (refine ⟨2, by norm_num, ?_⟩; simp [sq, Matrix.mul_apply, Fin.sum_univ_three, cycle]; done)
    | (refine ⟨3, by norm_num, ?_⟩; simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, cycle])

private theorem averageOutDegree_cycle : averageOutDegree cycle = 1 := by
  have h (u : Fin 3) : #{v | 0 < cycle u v} = 1 := by
    rw [Finset.filter_congr fun v _ => show 0 < cycle u v ↔ v = u + 1 by
      by_cases huv : v = u + 1 <;> simp [cycle, huv]]
    simp [Finset.filter_eq']
  simp [averageOutDegree, h]

-- On the directed cycle, a single mutant reaches fixation with probability at most `1/2`,
-- for every `r > 1`.
example {r : ℝ} (hr : 1 < r) : fixationProb cycle r ≤ 1 / 2 := by
  have h := (fixationProb_le_averageOutDegree cycle cycle_isIrreducible cycle_loop hr).2.2.1
  rw [averageOutDegree_cycle] at h
  norm_num at h
  exact h

end DomainsTest.Biology.Ecology.DeathBirthMoran
