/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DeathBirthMoran
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for the death-Birth Moran process on a weighted graph

* The two-vertex graph with an edge of weight `1` each way. From a single mutant, the vacancy at
  the mutant's vertex is filled by the resident and the vacancy at the other vertex by the mutant,
  so each transition has probability `1/2` and a single mutant reaches fixation with probability
  `1/2`, for every `r > 0`. Its average out-degree is `1`, so the out-degree bound
  `d r / (d r + d + r - 1)` is `1/2` for every `r > 1`: the bound is attained. The value `1/2` is
  also the source's complete-graph formula
  `ρ_dB(K_N, r) = (1 - 1/N) (1 - 1/r) / (1 - 1/r^(N-1))` (its Eq. (2), for `r ≠ 1`) at `N = 2`.
* The unweighted complete graph on three vertices. A vacancy whose two candidates are a mutant
  and a resident is filled by the mutant with probability `r / (r + 1)`. Solving the first-step
  equations of the six transient states gives `ρ_dB = 2 r / (3 (r + 1))` for every `r > 0`, which
  is the source's Eq. (2) at `N = 3` for `r ≠ 1`. The average out-degree is `2`, and `ρ_dB` is
  below the out-degree bound `2 r / (3 r + 1)` for every `r > 1`.
* A single vertex with no self-loop is not irreducible, so the theorem excludes it.
* The directed cycle `0 → 1 → 2 → 0` with weight `1` on each edge: it is strongly connected
  (irreducible) with average out-degree `1`, so a single mutant reaches fixation with probability
  at most `1/2`.

Source: J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Limits on amplifiers of
natural selection under death-Birth updating", PLoS Comput. Biol. 16 (2020) e1007494, Eq. (2) and
Lemma 1.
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

/-! ### The complete graph on three vertices -/

-- The unweighted complete graph on three vertices.
private noncomputable def complete : Matrix (Fin 3) (Fin 3) ℝ := fun u v => if u = v then 0 else 1

private theorem complete_nonneg (u v : Fin 3) : 0 ≤ complete u v := by
  unfold complete
  split_ifs <;> norm_num

private theorem complete_in (v : Fin 3) : ∃ u, 0 < complete u v :=
  ⟨v + 1, by fin_cases v <;> simp [complete]⟩

-- From `{0}`, the vacancy at `1` is filled by the mutant at `0` with probability `r / (r + 1)`.
example {r : ℝ} (hr : 0 < r) : transitionMatrix complete r {0} {0, 1} = r / (3 * (r + 1)) := by
  simp (config := { decide := true }) [transitionMatrix, Fin.sum_univ_three, complete, fitness,
    replace]
  field_simp

private theorem complete_first_step {r : ℝ} (hr : 0 < r) (S : Finset (Fin 3)) :
    fixationProbFrom complete r S = 3⁻¹ * ∑ v, ∑ u, complete u v * fitness r S u /
      (∑ u', complete u' v * fitness r S u') * fixationProbFrom complete r (replace S u v) := by
  rw [fixationProbFrom_eq_sum complete_nonneg hr complete_in, sum_transitionMatrix_mul]
  norm_num

-- The first-step equations of the six transient states, summed over the singletons and over the
-- pairs, determine the average `ρ_dB`.
private theorem fixationProb_complete {r : ℝ} (hr : 0 < r) :
    fixationProb complete r = 2 * r / (3 * (r + 1)) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hr1 : r + 1 ≠ 0 := by positivity
  have e0 := complete_first_step hr {0}
  have e1 := complete_first_step hr {1}
  have e2 := complete_first_step hr {2}
  have e01 := complete_first_step hr {0, 1}
  have e02 := complete_first_step hr {0, 2}
  have e12 := complete_first_step hr {1, 2}
  have h10 : (insert 1 {0} : Finset (Fin 3)) = {0, 1} := by decide
  have h20 : (insert 2 {0} : Finset (Fin 3)) = {0, 2} := by decide
  have h21 : (insert 2 {1} : Finset (Fin 3)) = {1, 2} := by decide
  have u01 : (insert 2 {0, 1} : Finset (Fin 3)) = univ := by decide
  have u02 : (insert 1 {0, 2} : Finset (Fin 3)) = univ := by decide
  have u12 : (insert 0 {1, 2} : Finset (Fin 3)) = univ := by decide
  have d01 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
  have d02 : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
  have d12 : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
  have empty := fixationProbFrom_empty complete_nonneg hr complete_in
  have full := fixationProbFrom_univ complete_nonneg hr complete_in
  simp (config := { decide := true }) [Fin.sum_univ_three, complete, fitness, replace,
    h10, h20, h21, u01, u02, u12, d01, d02, d12, empty, full] at e0 e1 e2 e01 e02 e12
  set ρ := fixationProbFrom complete r with hρ
  have E0 : 3 * (r + 1) * ρ {0} = r * ρ {0, 1} + ρ {0} + r * ρ {0, 2} + ρ {0} := by
    linear_combination (norm := skip) (3 * (r + 1)) * e0
    field_simp
    ring
  have E1 : 3 * (r + 1) * ρ {1} = r * ρ {0, 1} + ρ {1} + ρ {1} + r * ρ {1, 2} := by
    linear_combination (norm := skip) (3 * (r + 1)) * e1
    field_simp
    ring
  have E2 : 3 * (r + 1) * ρ {2} = ρ {2} + r * ρ {0, 2} + ρ {2} + r * ρ {1, 2} := by
    linear_combination (norm := skip) (3 * (r + 1)) * e2
    field_simp
    ring
  have E01 : 3 * (r + 1) * ρ {0, 1} = r * ρ {0, 1} + ρ {1} + r * ρ {0, 1} + ρ {0} + (r + 1) := by
    linear_combination (norm := skip) (3 * (r + 1)) * e01
    field_simp
    ring
  have E02 : 3 * (r + 1) * ρ {0, 2} = ρ {2} + r * ρ {0, 2} + (r + 1) + r * ρ {0, 2} + ρ {0} := by
    linear_combination (norm := skip) (3 * (r + 1)) * e02
    field_simp
    ring
  have E12 : 3 * (r + 1) * ρ {1, 2} = (r + 1) + ρ {2} + r * ρ {1, 2} + ρ {1} + r * ρ {1, 2} := by
    linear_combination (norm := skip) (3 * (r + 1)) * e12
    field_simp
    ring
  have key : 3 * (r + 1) * ((r + 1) * (ρ {0} + ρ {1} + ρ {2}) - 2 * r) = 0 := by
    linear_combination (r + 3) * (E0 + E1 + E2) + 2 * r * (E01 + E02 + E12)
  have hA : (r + 1) * (ρ {0} + ρ {1} + ρ {2}) = 2 * r := by
    rcases mul_eq_zero.1 key with h | h
    · exact absurd h (by positivity)
    · linarith
  simp only [fixationProb, Fin.sum_univ_three, Fintype.card_fin]
  rw [div_eq_div_iff (by norm_num) (by positivity)]
  linear_combination 3 * hA

-- The source's closed form `(1 - 1/N) (1 - 1/r) / (1 - 1/r^(N-1))` at `N = 3`, for `r ≠ 1`.
example {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    fixationProb complete r = (1 - 1 / 3) * (1 - 1 / r) / (1 - 1 / r ^ 2) := by
  have h1 : r - 1 ≠ 0 := sub_ne_zero.2 hr1
  have h2 : r + 1 ≠ 0 := by positivity
  have h3 : r ^ 2 - 1 ≠ 0 := by
    rw [show r ^ 2 - 1 = (r - 1) * (r + 1) by ring]
    exact mul_ne_zero h1 h2
  rw [fixationProb_complete hr]
  field_simp
  ring

private theorem averageOutDegree_complete : averageOutDegree complete = 2 := by
  have h (u : Fin 3) : #{v | 0 < complete u v} = 2 := by
    rw [Finset.filter_congr fun v _ => show 0 < complete u v ↔ u ≠ v by
      by_cases huv : u = v <;> simp [complete, huv]]
    simp [Finset.filter_ne]
  simp [averageOutDegree, h]

-- On the complete graph the out-degree bound `2 r / (3 r + 1)` is strict, for every `r > 1`.
example {r : ℝ} (hr : 1 < r) :
    fixationProb complete r <
      averageOutDegree complete * r / (averageOutDegree complete * r + averageOutDegree complete +
        r - 1) := by
  rw [fixationProb_complete (by linarith), averageOutDegree_complete,
    div_lt_div_iff₀ (by positivity) (by linarith)]
  nlinarith

/-! ### A single vertex -/

-- Strong connectivity through paths of positive length excludes a single vertex with no
-- self-loop, on which the bound would read `ρ_dB ≤ 0`.
example : ¬ (0 : Matrix Unit Unit ℝ).IsIrreducible := fun h =>
  not_nontrivial Unit (nontrivial_of_isIrreducible h fun _ => rfl)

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
