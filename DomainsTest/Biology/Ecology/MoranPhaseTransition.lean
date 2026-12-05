/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MoranPhaseTransition
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.NormNum

/-!
# Tests for the degree potential of the birth-death Moran process

The star `S_3` centred at `0` is the path `1 - 0 - 2`: the centre has degree `2` and the two leaves
degree `1`.

* The potential of the whole vertex set is `φ(V) = 1/2 + 1 + 1 = 5/2`, and the drift from the leaf
  `1` to the other vertices is `Dr({1}, {0, 2}) = 1 / (1 · 2) = 1/2`.
* With mutant fitness `r = 2`, the expected change of the potential in one step from `{1}` is
  `(2 - 1) / (3 + (2 - 1) · 1) · 1/2 = 1/8`, at least the bound `(2 - 1) / (2 · 3) · 1/2 = 1/12`
  of Lemma 8 of Goldberg, Lapinskas and Richerby.
* A neutral mutant fixes from a leaf with probability `1 / (5/2) = 2/5`, from the centre with
  probability `(1/2) / (5/2) = 1/5`, and from a uniformly random vertex with probability
  `(2/5 + 1/5 + 2/5) / 3 = 1/3`; from a leaf it dies out with probability `3/5`.
* A mutant of fitness `2` placed at a uniformly random vertex fixes with probability at least
  `1/3`, and one of fitness `1/2` with probability at most `1/3`.
* The extinction probability is `1` from `∅` and `0` from the whole vertex set.
* On the clique `K_3`, which is connected and regular of degree `2`, a single mutant of fitness `2`
  fixes with the probability `(1 - 2⁻¹) / (1 - 2⁻³) = 4/7` of the well-mixed Moran process.
* On the cliques `K_n`, for some `C > 0` and all large `n`, a single mutant of fitness `2` fixes
  with probability at least `exp (C (log n)^{1/3}) / n`, and one of fitness `1/2` with
  probability less than `1 / n^2`.
-/

namespace DomainsTest.Biology.Ecology.MoranPhaseTransition

open Finset Domains.Biology.Ecology.MoranPhaseTransition
open Domains.Biology.Ecology.BirthDeathMoran (fixationProb fixationProbFrom transitionMatrix)
open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation)
open SimpleGraph (starGraph)

-- The star `S_3` centred at `0`.
private abbrev star3 : SimpleGraph (Fin 3) := starGraph 0

private theorem degree_star3_zero : star3.degree 0 = 2 := by
  rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin]

private theorem degree_star3_one : star3.degree 1 = 1 :=
  SimpleGraph.degree_starGraph_of_ne_center (by decide)

private theorem degree_star3_two : star3.degree 2 = 1 :=
  SimpleGraph.degree_starGraph_of_ne_center (by decide)

/-! ### The potential and the drift -/

example : potential star3 univ = 5 / 2 := by
  rw [potential, Fin.sum_univ_three, degree_star3_zero, degree_star3_one, degree_star3_two]
  norm_num

example : potential star3 {1} = 1 := by
  simp [potential, degree_star3_one]

example : drift star3 {1} (univ \ {1}) = 1 / 2 := by
  rw [show (univ \ {1} : Finset (Fin 3)) = {0, 2} by decide]
  simp [drift, SimpleGraph.starGraph_adj, degree_star3_zero, degree_star3_one]

/-! ### The expected change of the potential -/

example : ∑ T, transitionMatrix star3 (fun _ => 2) (fun _ => 1) {1} T * potential star3 T -
    potential star3 {1} = 1 / 8 := by
  rw [sum_transitionMatrix_mul_potential two_pos,
    show (univ \ {1} : Finset (Fin 3)) = {0, 2} by decide]
  simp [drift, SimpleGraph.starGraph_adj, degree_star3_zero, degree_star3_one]
  norm_num

example : (2 - 1) / (2 * Fintype.card (Fin 3)) * drift star3 {1} (univ \ {1}) ≤
    ∑ T, transitionMatrix star3 (fun _ => 2) (fun _ => 1) {1} T * potential star3 T -
      potential star3 {1} :=
  sub_one_div_mul_drift_le one_le_two {1}

/-! ### Neutral fixation and extinction -/

example : fixationProbFrom star3 (fun _ => 1) (fun _ => 1) {1} = 2 / 5 := by
  rw [fixationProbFrom_one (SimpleGraph.connected_starGraph 0)]
  simp only [potential, sum_singleton, Fin.sum_univ_three, degree_star3_zero, degree_star3_one,
    degree_star3_two]
  norm_num

example : fixationProbFrom star3 (fun _ => 1) (fun _ => 1) {0} = 1 / 5 := by
  rw [fixationProbFrom_one (SimpleGraph.connected_starGraph 0)]
  simp only [potential, sum_singleton, Fin.sum_univ_three, degree_star3_zero, degree_star3_one,
    degree_star3_two]
  norm_num

example : fixationProb star3 (fun _ => 1) (fun _ => 1) = 1 / 3 := by
  rw [fixationProb_one (SimpleGraph.connected_starGraph 0), Fintype.card_fin]
  norm_num

example : extinctionProbFrom star3 (fun _ => 1) (fun _ => 1) {1} = 3 / 5 := by
  have h := extinctionProbFrom_add_fixationProbFrom (SimpleGraph.connected_starGraph (0 : Fin 3))
    (fun _ => one_pos) (fun _ => one_pos) {1}
  rw [fixationProbFrom_one (SimpleGraph.connected_starGraph 0)] at h
  simp only [potential, sum_singleton, Fin.sum_univ_three, degree_star3_zero, degree_star3_one,
    degree_star3_two] at h
  norm_num at h
  linarith

example : extinctionProbFrom star3 (fun _ => 2) (fun _ => 1) ∅ = 1 :=
  extinctionProbFrom_empty (fun _ => two_pos) (fun _ => one_pos)

example : extinctionProbFrom star3 (fun _ => 2) (fun _ => 1) univ = 0 :=
  extinctionProbFrom_univ (fun _ => two_pos) (fun _ => one_pos)

/-! ### Advantageous and disadvantageous mutants -/

example : 1 / 3 ≤ fixationProb star3 (fun _ => 2) (fun _ => 1) := by
  have h := inv_card_le_fixationProb (SimpleGraph.connected_starGraph (0 : Fin 3)) one_le_two
  rwa [Fintype.card_fin, Nat.cast_ofNat] at h

example : fixationProb star3 (fun _ => 1 / 2) (fun _ => 1) ≤ 1 / 3 := by
  have h := fixationProb_le_inv_card (SimpleGraph.connected_starGraph (0 : Fin 3))
    (r := 1 / 2) (by norm_num) (by norm_num)
  rwa [Fintype.card_fin, Nat.cast_ofNat] at h

/-! ### The clique -/

example : fixationProb (⊤ : SimpleGraph (Fin 3)) (fun _ => 2) (fun _ => 1) = 4 / 7 := by
  rw [fixationProb_of_isRegular SimpleGraph.connected_top SimpleGraph.IsRegularOfDegree.top
    two_pos, Fintype.card_fin, moranFixation]
  norm_num

-- The cliques `K_n` with `n ≥ 1` are connected and regular of degree `n - 1`.
example : ∃ C > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    Real.exp (C * Real.log n ^ (1 / 3 : ℝ)) / n ≤
      fixationProb (⊤ : SimpleGraph (Fin n)) (fun _ => 2) (fun _ => 1) := by
  obtain ⟨C, hC, N, hN⟩ := (fixationProb_phase_transition_of_isRegular.{0}).2.1 2 one_lt_two
  refine ⟨C, hC, max N 1, fun n hn => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h := hN (Fin n) ⊤ _ SimpleGraph.connected_top SimpleGraph.IsRegularOfDegree.top
    (by rw [Fintype.card_fin]; omega)
  rwa [Fintype.card_fin] at h

example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    fixationProb (⊤ : SimpleGraph (Fin n)) (fun _ => 1 / 2) (fun _ => 1) <
      1 / (n : ℝ) ^ (2 : ℝ) := by
  obtain ⟨N, hN⟩ := (fixationProb_phase_transition_of_isRegular.{0}).2.2 2 two_pos (1 / 2)
    (by norm_num)
  refine ⟨max N 1, fun n hn => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h := (hN (Fin n) ⊤ _ SimpleGraph.connected_top SimpleGraph.IsRegularOfDegree.top
    (by rw [Fintype.card_fin]; omega)).1 (by norm_num)
  rwa [Fintype.card_fin] at h

end DomainsTest.Biology.Ecology.MoranPhaseTransition
