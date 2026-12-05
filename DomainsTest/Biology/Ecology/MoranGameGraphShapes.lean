/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MoranGameGraphShapes
import Mathlib.Tactic.NormNum

/-!
# Tests for the graph shapes of the fixation probability in the two-strategy Moran game

Each of the eight evolutionary scenarios of `moranGame_fixation_graph_shapes` occurs, at
`w = 1` and small pay-off matrices with `N = 2` or `N = 3`: the tests record the relative
fitnesses `r 1` and `r (N-1)`, which fix the invasion arrows, and the fixation probabilities
`ρ_A = π 1` and `ρ_B = 1 - π (N-1)` of single mutants, which fix the replacement arrows, each
compared with the neutral value `1 / N`.

* Dominance: `!![1, 1; 2, 1]` with `N = 2` (`r 1 < 1`, `ρ_A < 1/2 < ρ_B`), and `!![1, 2; 1, 1]`
  with `N = 2` (`r 1 > 1`, `ρ_B < 1/2 < ρ_A`).
* Coexistence (`r 1 > 1 > r 2`) with `N = 3`: `!![1, 2; 2, 1]` (both `ρ_A` and `ρ_B` above
  `1/3`), `!![1, 4; 3, 1]` (`ρ_A` above, `ρ_B` below) and `!![1, 3; 3, 2]` (`ρ_A` below, `ρ_B`
  above).
* Coordination (`r 1 < 1 < r 2`) with `N = 3`: `!![2, 1; 1, 2]` (both below `1/3`),
  `!![2, 2; 1, 4]` (`ρ_A` above, `ρ_B` below) and `!![4, 1; 2, 2]` (`ρ_A` below, `ρ_B` above).

The neutral case `w = 0` gives `π i = i / N`, and the fitnesses of the game with `N = 3`,
`w = 1/2` and `!![1, 2; 3, 4]` are the ones the model prescribes. Two tests apply the results:
`moranGame_fixation_graph_shapes` gives the crossing index `2 = N - 1` of the `N = 3` example
with `!![23/4, 33/4; 10, 1]`, and `fixation_lt_div_of_dominance_B` puts the whole graph of the
game with `N = 4` and `!![1, 1; 2, 1]` below the neutral line.
-/

namespace DomainsTest.Biology.Ecology.MoranGameGraphShapes

open Domains.Biology.Ecology.MoranGameGraphShapes
open MathlibExt.Probability.BirthDeathChain (prob rho scale)

-- The fitnesses are the pay-offs averaged over the rest of the population, mixed with the
-- baseline `1 - w`.
example : fitA 3 1 2 (1 / 2) 2 = 1 / 2 + 1 / 2 * ((1 * 1 + 2 * 1) / 2) := by
  norm_num [fitA]

example : fitB 3 3 4 (1 / 2) 2 = 1 / 2 + 1 / 2 * ((3 * 2 + 4 * 0) / 2) := by
  norm_num [fitB]

-- Dominance of `B`: `r 1 < 1`, `ρ_A < 1/2` and `ρ_B > 1/2`.
example : ratio 2 1 1 2 1 1 1 = 1 / 2 ∧ fixation 2 1 1 2 1 1 1 = 1 / 3 ∧
    1 - fixation 2 1 1 2 1 1 1 = 2 / 3 := by
  norm_num [ratio, fixation, scale, rho, up, down, fitA, fitB, Finset.sum_range_succ,
    Finset.prod_range_succ]

-- Dominance of `A`: `r 1 > 1`, `ρ_A > 1/2` and `ρ_B < 1/2`.
example : ratio 2 1 2 1 1 1 1 = 2 ∧ fixation 2 1 2 1 1 1 1 = 2 / 3 ∧
    1 - fixation 2 1 2 1 1 1 1 = 1 / 3 := by
  norm_num [ratio, fixation, scale, rho, up, down, fitA, fitB, Finset.sum_range_succ,
    Finset.prod_range_succ]

-- Coexistence with both replacement arrows against the neutral value: `ρ_A, ρ_B > 1/3`.
example : ratio 3 1 2 2 1 1 1 = 4 / 3 ∧ ratio 3 1 2 2 1 1 2 = 3 / 4 ∧
    fixation 3 1 2 2 1 1 1 = 4 / 11 ∧ 1 - fixation 3 1 2 2 1 1 2 = 4 / 11 := by
  norm_num [ratio, fixation, scale, rho, up, down, fitA, fitB, Finset.sum_range_succ,
    Finset.prod_range_succ]

-- Coexistence with `ρ_A > 1/3 > ρ_B`.
example : ratio 3 1 4 3 1 1 1 = 2 ∧ ratio 3 1 4 3 1 1 2 = 5 / 6 ∧
    fixation 3 1 4 3 1 1 1 = 10 / 21 ∧ 1 - fixation 3 1 4 3 1 1 2 = 2 / 7 := by
  norm_num [ratio, fixation, scale, rho, up, down, fitA, fitB, Finset.sum_range_succ,
    Finset.prod_range_succ]

-- Coexistence with `ρ_B > 1/3 > ρ_A`.
example : ratio 3 1 3 3 2 1 1 = 6 / 5 ∧ ratio 3 1 3 3 2 1 2 = 2 / 3 ∧
    fixation 3 1 3 3 2 1 1 = 12 / 37 ∧ 1 - fixation 3 1 3 3 2 1 2 = 15 / 37 := by
  norm_num [ratio, fixation, scale, rho, up, down, fitA, fitB, Finset.sum_range_succ,
    Finset.prod_range_succ]

-- Coordination with both fixation probabilities below the neutral value.
example : ratio 3 2 1 1 2 1 1 = 2 / 3 ∧ ratio 3 2 1 1 2 1 2 = 3 / 2 ∧
    fixation 3 2 1 1 2 1 1 = 2 / 7 ∧ 1 - fixation 3 2 1 1 2 1 2 = 2 / 7 := by
  norm_num [ratio, fixation, scale, rho, up, down, fitA, fitB, Finset.sum_range_succ,
    Finset.prod_range_succ]

-- Coordination with `ρ_A > 1/3 > ρ_B`.
example : ratio 3 2 2 1 4 1 1 = 4 / 5 ∧ ratio 3 2 2 1 4 1 2 = 2 ∧
    fixation 3 2 2 1 4 1 1 = 8 / 23 ∧ 1 - fixation 3 2 2 1 4 1 2 = 5 / 23 := by
  norm_num [ratio, fixation, scale, rho, up, down, fitA, fitB, Finset.sum_range_succ,
    Finset.prod_range_succ]

-- Coordination with `ρ_B > 1/3 > ρ_A`.
example : ratio 3 4 1 2 2 1 1 = 1 / 2 ∧ ratio 3 4 1 2 2 1 2 = 5 / 4 ∧
    fixation 3 4 1 2 2 1 1 = 5 / 23 ∧ 1 - fixation 3 4 1 2 2 1 2 = 8 / 23 := by
  norm_num [ratio, fixation, scale, rho, up, down, fitA, fitB, Finset.sum_range_succ,
    Finset.prod_range_succ]

/-! ### Applying the results -/

-- The step matrix of the game with `N = 2`, the pay-off matrix `!![1, 1; 2, 1]` and `w = 1` is
-- stochastic, and from the interior state the chain moves up with probability `1/6`: the
-- mutant reproduces with probability `f 1 / (f 1 + g 1) = 1/3` and the resident dies with
-- probability `1/2`.
example : gameMatrix 2 1 1 2 1 1 ∈ Matrix.rowStochastic ℝ (Fin 3) :=
  gameMatrix_mem_rowStochastic (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

example : gameMatrix 2 1 1 2 1 1 1 2 = 1 / 6 := by
  norm_num [gameMatrix, prob, up, fitA, fitB]

-- In the dominance scenario `B ←← A`, here with `N = 4` and the pay-off matrix `!![1, 1; 2, 1]`
-- at `w = 1`, where `r 1 = 3/4` and `r 3 = 1/2`, the graph is below the neutral line at every
-- interior state.
example : ∀ i, 1 ≤ i → i < 4 → fixation 4 1 1 2 1 1 i < (i : ℝ) / 4 := by
  intro i hi0 hi4
  refine fixation_lt_div_of_dominance_B (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ hi0 hi4
  · norm_num [ratio, fitA, fitB]
  · norm_num [ratio, fitA, fitB]

-- The crossing index of the `N = 3` example of the page, with `w = 1` and the pay-off matrix
-- `!![23/4, 33/4; 10, 1]`, is the unique index in `{2}`, that is, `N - 1`: the bounds
-- `2 ≤ ibar < 3` of the stating theorem leave no other value.
example : ∃! ibar : ℕ, 2 ≤ ibar ∧ ibar < 3 ∧
    (∀ i, 1 ≤ i → i < ibar → (i : ℝ) / 3 ≤ fixation 3 (23 / 4) (33 / 4) 10 1 1 i) ∧
    ∀ i, ibar ≤ i → i < 3 → fixation 3 (23 / 4) (33 / 4) 10 1 1 i < (i : ℝ) / 3 := by
  obtain ⟨hr1, hr2, hp1, hp2⟩ := crossing_at_pred_example
  have H := moranGame_fixation_graph_shapes (N := 3) (a := 23 / 4) (b := 33 / 4) (c := 10)
    (d := 1) (w := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact (H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hr1]; norm_num) (by rw [hr2]; norm_num)).2.1
    (by rw [hp1]; norm_num) (by rw [hp2]; norm_num)

-- The neutral case `w = 0` gives the fixation probabilities `i / N`.
example : fixation 4 1 2 3 4 0 1 = 1 / 4 ∧ fixation 4 1 2 3 4 0 2 = 2 / 4 ∧
    fixation 4 1 2 3 4 0 3 = 3 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [fixation_eq_of_neutral (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)] <;> norm_num

end DomainsTest.Biology.Ecology.MoranGameGraphShapes
