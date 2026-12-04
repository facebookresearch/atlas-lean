/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.BdDbMoran
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Bd and Db updating on weighted graphs

* The graph with one unit-weight edge between two vertices (`α = 1`). From the single mutant at
  `0`, under Bd updating the mutant reproduces with probability `r / (r + 1)` and its offspring
  replaces the wild type, which is fixation; otherwise the wild type replaces the mutant. Under Db
  updating the wild type dies with probability `1 / (t + 1)` and is replaced by the mutant's
  offspring. The one-step entries of `bdMatrix` and `dbMatrix` give these probabilities, and
  `fixationProbFrom_bd_db_of_isSymm_of_regular` gives the fixation probabilities
  `(1 - r⁻¹) / (1 - r⁻¹ ^ 2) = r / (r + 1)` and `(1 - t) / (1 - t ^ 2) = 1 / (t + 1)`.
* On the same graph, Db updating with death parameter `1 / r` and Bd updating with birth
  parameter `r` both give the fixation probability of the well-mixed Moran process with two
  individuals, also for `r = 1`, where it is `1 / 2`.
* The two disjoint edges of item 5: the Bd formula would give `4 / 5`, the fixation probability
  is `0`.
-/

namespace DomainsTest.Biology.Ecology.BdDbMoran

open Finset Domains.Biology.Ecology.BdDbMoran
open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation)

-- One unit-weight edge between the two vertices of `Fin 2`.
private def oneEdge : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

private theorem oneEdge_nonneg (i j : Fin 2) : 0 ≤ oneEdge i j := by
  fin_cases i <;> fin_cases j <;> simp [oneEdge]

private theorem oneEdge_isSymm : oneEdge.IsSymm :=
  Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [oneEdge]

private theorem oneEdge_row (i : Fin 2) : ∑ j, oneEdge i j = 1 := by
  fin_cases i <;> simp [oneEdge, Fin.sum_univ_two]

private theorem oneEdge_connected : (SimpleGraph.fromRel fun i j => 0 < oneEdge i j).Connected := by
  have h : (SimpleGraph.fromRel fun i j => 0 < oneEdge i j) = ⊤ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oneEdge]
  rw [h]
  exact SimpleGraph.connected_top

/-! ### One step from the single mutant at `0` -/

example (r : ℝ) (hr : 0 < r) : bdMatrix oneEdge r {0} univ = r / (r + 1) := by
  have hr1 : r + 1 ≠ 0 := by positivity
  have e1 : ({1, 0} : Finset (Fin 2)) = univ := by decide
  have e2 : (∅ : Finset (Fin 2)) ≠ univ := by decide
  simp [bdMatrix, replacementMatrix, bdWeight, Domains.Biology.Ecology.DeathBirthMoran.fitness,
    Domains.Biology.Ecology.DeathBirthMoran.replace, Fin.sum_univ_two, oneEdge, e1, e2]

example (t : ℝ) (ht : 0 < t) : dbMatrix oneEdge t {0} univ = 1 / (t + 1) := by
  have ht1 : t + 1 ≠ 0 := by positivity
  have e1 : ({1, 0} : Finset (Fin 2)) = univ := by decide
  have e2 : (∅ : Finset (Fin 2)) ≠ univ := by decide
  simp [dbMatrix, replacementMatrix, dbWeight, Domains.Biology.Ecology.DeathBirthMoran.fitness,
    Domains.Biology.Ecology.DeathBirthMoran.replace, Fin.sum_univ_two, oneEdge, e1, e2]

/-! ### Fixation probabilities -/

example (r : ℝ) (hr : 0 < r) (hr1 : r ≠ 1) :
    fixationProbFrom (bdMatrix oneEdge r) {0} = r / (r + 1) := by
  rw [(fixationProbFrom_bd_db_of_isSymm_of_regular oneEdge_nonneg oneEdge_isSymm one_pos
    oneEdge_row oneEdge_connected hr hr {0}).2.1 hr1]
  have hr0 : r ≠ 0 := hr.ne'
  have hr2 : r + 1 ≠ 0 := by positivity
  have hx : 1 - r⁻¹ ≠ 0 := sub_ne_zero.mpr fun h => hr1 (inv_eq_one.mp h.symm)
  have hfac : 1 - r⁻¹ ^ 2 = (1 - r⁻¹) * (1 + r⁻¹) := by ring
  simp only [card_singleton, Fintype.card_fin, pow_one]
  rw [hfac, ← div_div, div_self hx]
  field_simp

example (t : ℝ) (ht : 0 < t) (ht1 : t ≠ 1) :
    fixationProbFrom (dbMatrix oneEdge t) {0} = 1 / (t + 1) := by
  rw [(fixationProbFrom_bd_db_of_isSymm_of_regular oneEdge_nonneg oneEdge_isSymm one_pos
    oneEdge_row oneEdge_connected ht ht {0}).2.2.1 ht1]
  have hd : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
  simp only [card_singleton, Fintype.card_fin, pow_one, hd]
  field_simp
  ring

-- Db updating with death parameter `1 / r` and Bd updating with birth parameter `r` give the
-- fixation probability of the well-mixed Moran process; for `r = 1` it is `1 / 2`.
example (r : ℝ) (hr : 0 < r) :
    fixationProbFrom (dbMatrix oneEdge r⁻¹) {0} = moranFixation r 2 1 := by
  obtain ⟨h1, h2⟩ := (fixationProbFrom_bd_db_of_isSymm_of_regular oneEdge_nonneg oneEdge_isSymm
    one_pos oneEdge_row oneEdge_connected hr hr {0}).2.2.2.1
  simpa [h2] using h1

example : fixationProbFrom (bdMatrix oneEdge 1) {0} = 1 / 2 := by
  have h := (fixationProbFrom_bd_db_of_isSymm_of_regular oneEdge_nonneg oneEdge_isSymm one_pos
    oneEdge_row oneEdge_connected one_pos one_pos {0}).2.2.2.1.2
  simpa [moranFixation] using h

/-! ### Two disjoint edges -/

example : fixationProbFrom (bdMatrix twoEdges 2) {0, 1} = 0 ∧
    (1 - (2 : ℝ)⁻¹ ^ 2) / (1 - (2 : ℝ)⁻¹ ^ 4) = 4 / 5 := by
  obtain ⟨-, -, -, -, hbd, -, h⟩ := (fixationProbFrom_bd_db_of_isSymm_of_regular oneEdge_nonneg
    oneEdge_isSymm one_pos oneEdge_row oneEdge_connected one_pos one_pos {0}).2.2.2.2
  exact ⟨(hbd 2 two_pos).2.2, by simpa using h⟩

end DomainsTest.Biology.Ecology.BdDbMoran
