/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MatrixGameCycling

/-! # Tests for regrets, duality gaps and cycling in matrix games -/

open Matrix Convexity Finset
open MathlibExt.Probability.LearningTheory.NoRegretEquilibrium
open MathlibExt.GameTheory.MatrixGameCycling
open MathlibExt.GameTheory.SupportEnumeration (realMatrix matchingPenniesA)

namespace MathlibExtTest.GameTheory.MatrixGameCycling

/-- Matching pennies as a real matrix game. -/
local notation "MP" => Matrix.of (realMatrix matchingPenniesA)

/-- Exercise: regrets on short prefixes of the cycle, computed by hand. After one round the
column player regrets not having played column `1`: `u(0,0) - u(0,1) = 1 - (-1) = 2`. -/
example : colRegret MP (cycleP 1) (cycleQ 1) 1 = 2 := by
  rw [cycle_colRegret_eq]
  simp [cycleRow, cycleCol, realMatrix_matchingPenniesA_apply]
  norm_num

/-- After three rounds the row player's regret against row `0` is `-2`. -/
example : rowRegret MP (cycleP 3) (cycleQ 3) 0 = -2 := by
  rw [cycle_rowRegret_eq]
  simp [sum_range_succ, cycleRow, cycleCol, realMatrix_matchingPenniesA_apply]
  norm_num

/-- After one round the duality gap of the averages is `2`. -/
example : dualityGap MP (avgStrategy (by norm_num) (cycleP 1))
    (avgStrategy (by norm_num) (cycleQ 1)) = 2 := by
  rw [cycle_dualityGap_avg_eq]
  norm_num

/-- After six rounds the duality gap of the averages is `1 / 3`. -/
example : dualityGap MP (avgStrategy (by norm_num) (cycleP 6))
    (avgStrategy (by norm_num) (cycleQ 6)) = 1 / 3 := by
  rw [cycle_dualityGap_avg_eq]
  norm_num

/-- After eight rounds (two blocks) the averages have duality gap zero. -/
example : dualityGap MP (avgStrategy (by norm_num) (cycleP 8))
    (avgStrategy (by norm_num) (cycleQ 8)) = 0 := by
  rw [cycle_dualityGap_avg_eq]
  norm_num

/-- The same through the block form. -/
example : dualityGap MP (avgStrategy (by norm_num) (cycleP (4 * 2)))
    (avgStrategy (by norm_num) (cycleQ (4 * 2))) = 0 :=
  cycle_dualityGap_avg_block (k := 2) (by norm_num)

/-- The gap of the averages after six rounds, `1 / 3`, differs from the gap `2` of the profile
played in round `5`. -/
example : dualityGap MP (avgStrategy (by norm_num) (cycleP 6))
      (avgStrategy (by norm_num) (cycleQ 6)) ≠
    dualityGap MP (StdSimplex.single (cycleRow 5)) (StdSimplex.single (cycleCol 5)) := by
  rw [cycle_dualityGap_avg_eq, cycle_dualityGap_last]
  norm_num

/-- The profile of round `1000` still has gap `2`. -/
example : dualityGap MP (StdSimplex.single (cycleRow 1000))
    (StdSimplex.single (cycleCol 1000)) = 2 :=
  cycle_dualityGap_last 1000

/-- The pure gap does not shrink with the horizon: in no round `t` is it smaller than `1`. -/
example : ¬ ∃ t, dualityGap MP (StdSimplex.single (cycleRow t))
    (StdSimplex.single (cycleCol t)) < 1 := by
  rintro ⟨t, ht⟩
  rw [cycle_dualityGap_last] at ht
  norm_num at ht

/-- The general bound on any history, via the canonical approximate-saddle theorem. -/
example {T : ℕ} (hT : 0 < T) (p q : Fin T → StdSimplex ℝ (Fin 2)) (R : ℝ)
    (hrow : ∀ i, rowRegret MP p q i ≤ R)
    (hcol : ∀ j, colRegret MP p q j ≤ R) :
    dualityGap MP (avgStrategy hT p) (avgStrategy hT q) ≤ 2 * R / T := by
  have := dualityGap_avg_le hT MP p q hrow hcol
  rwa [← two_mul] at this

/-- The cancellation identity on the cycle at `T = 4`. -/
example (i j : Fin 2) :
    (rowRegret MP (cycleP 4) (cycleQ 4) i +
        colRegret MP (cycleP 4) (cycleQ 4) j) / 4 =
      (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ
          (MP *ᵥ (avgStrategy (by norm_num) (cycleQ 4)).weights) -
        (avgStrategy (by norm_num) (cycleP 4)).weights ⬝ᵥ
          (MP *ᵥ (StdSimplex.single (R := ℝ) j).weights) := by
  have := rowRegret_add_colRegret_div (T := 4) (by norm_num) MP (cycleP 4)
    (cycleQ 4) i j
  rwa [show ((4 : ℕ) : ℝ) = 4 by norm_num] at this

/-- Negative control: the stage payoffs cancel only with consistent signs. After one round of the
cycle the row regret against row `1` is `-2` and the column regret against column `1` is `2`;
their sum is the payoff difference `0`, while subtracting the column regret instead gives `-4`. -/
example : rowRegret MP (cycleP 1) (cycleQ 1) 1 = -2 ∧ colRegret MP (cycleP 1) (cycleQ 1) 1 = 2 ∧
    rowRegret MP (cycleP 1) (cycleQ 1) 1 - colRegret MP (cycleP 1) (cycleQ 1) 1 ≠ 0 := by
  rw [cycle_rowRegret_eq, cycle_colRegret_eq]
  simp [cycleRow, cycleCol, realMatrix_matchingPenniesA_apply]
  norm_num

/-- Bounded regret is a property of the path: along the synchronized play `(0, 0), (1, 1)`
repeated, the column player's regret against column `1` after four rounds is `4`. -/
example : colRegret MP (fun t : Fin 4 => StdSimplex.single (R := ℝ) (![0, 1, 0, 1] t : Fin 2))
    (fun t : Fin 4 => StdSimplex.single (R := ℝ) (![0, 1, 0, 1] t : Fin 2)) 1 = 4 := by
  simp only [colRegret, MathlibExt.GameTheory.CumulativeBestResponse.single_payoff_single,
    Fin.sum_univ_four]
  simp [realMatrix_matchingPenniesA_apply]
  norm_num

/-! ### The canonical external regret -/

open MathlibExt.GameTheory.Regret (externalRegret expectedLoss cumulativeLoss)

/-- A client of the canonical external regret: along the cycle the row player's external regret
for its losses `-(MP *ᵥ q t)` is at most `0` and the column player's for its losses `p t ᵥ* MP` is
at most `2`, and these two bounds alone give the gap bound `2 / T` of the averages. -/
example {T : ℕ} (hT : 0 < T) :
    externalRegret (fun t => ⇑(cycleP T t).weights) (fun t => -(MP *ᵥ (cycleQ T t).weights)) ≤ 0 ∧
      externalRegret (fun t => ⇑(cycleQ T t).weights) (fun t => ⇑(cycleP T t).weights ᵥ* MP) ≤
        2 ∧
      dualityGap MP (avgStrategy hT (cycleP T)) (avgStrategy hT (cycleQ T)) ≤ 2 / T := by
  have hr := (rowRegret_le_iff_externalRegret_le MP (cycleP T) (cycleQ T) 0).1
    (cycle_rowRegret_le T)
  have hc := (colRegret_le_iff_externalRegret_le MP (cycleP T) (cycleQ T) 2).1
    (fun j => (cycle_colRegret_bounds T j).2)
  refine ⟨hr, hc, ?_⟩
  have := dualityGap_avg_le_of_externalRegret_le hT MP (cycleP T) (cycleQ T) hr hc
  simpa using this

/-- The general bound from external regret, on any history of a `2 × 3` game. -/
example {T : ℕ} (hT : 0 < T) (A : Matrix (Fin 2) (Fin 3) ℝ) (p : Fin T → StdSimplex ℝ (Fin 2))
    (q : Fin T → StdSimplex ℝ (Fin 3)) (R : ℝ)
    (hrow : externalRegret (fun t => ⇑(p t).weights) (fun t => -(A *ᵥ (q t).weights)) ≤ R)
    (hcol : externalRegret (fun t => ⇑(q t).weights) (fun t => ⇑(p t).weights ᵥ* A) ≤ R) :
    dualityGap A (avgStrategy hT p) (avgStrategy hT q) ≤ 2 * R / T := by
  have := dualityGap_avg_le_of_externalRegret_le hT A p q hrow hcol
  rwa [← two_mul] at this

/-- Negative control for the signs: after one round of the cycle the row regret against row `1`
is `-2`, matching the losses `-(MP *ᵥ q t)`, while the unnegated payoffs `MP *ᵥ q t` as losses
would give `2`. -/
example : rowRegret MP (cycleP 1) (cycleQ 1) 1 = -2 ∧
    expectedLoss (fun t => ⇑(cycleP 1 t).weights) (fun t => MP *ᵥ (cycleQ 1 t).weights) -
      cumulativeLoss (fun t => MP *ᵥ (cycleQ 1 t).weights) 1 = 2 := by
  constructor
  · rw [cycle_rowRegret_eq]
    norm_num [cycleRow, cycleCol, realMatrix_matchingPenniesA_apply]
  · simp [expectedLoss, cumulativeLoss, cycleP, cycleQ, cycleRow, cycleCol, Matrix.mulVec,
      dotProduct, StdSimplex.single, Finsupp.single_apply, Fin.sum_univ_two,
      realMatrix_matchingPenniesA_apply]
    norm_num

/-! ### The loss convention of `OptimisticHedge` -/

/-- A `2 × 3` loss matrix. -/
noncomputable def L : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 1, 2], ![3, 4, 5]]

/-- At the pure profile `(0, 0)` the `OptimisticHedge` gap of `L` is `max_j L 0 j - min_i L i 0`,
which is `2 - 0 = 2`. -/
theorem optimisticHedge_dualityGap_L :
    MathlibExt.GameTheory.OptimisticHedge.dualityGap L
      ((StdSimplex.single (R := ℝ) (0 : Fin 2)).weights,
        (StdSimplex.single (R := ℝ) (0 : Fin 3)).weights) = 2 := by
  have hcol : MathlibExt.GameTheory.OptimisticHedge.colGain L
      (StdSimplex.single (R := ℝ) (0 : Fin 2)).weights = ![0, 1, 2] := by
    funext j
    fin_cases j <;>
      simp [MathlibExt.GameTheory.OptimisticHedge.colGain, L, StdSimplex.single, Fin.sum_univ_two]
  have hrow : MathlibExt.GameTheory.OptimisticHedge.rowLoss L
      (StdSimplex.single (R := ℝ) (0 : Fin 3)).weights = ![0, 3] := by
    funext i
    fin_cases i <;>
      simp [MathlibExt.GameTheory.OptimisticHedge.rowLoss, L, StdSimplex.single,
        Fin.sum_univ_three]
  have hsup : univ.sup' univ_nonempty (![0, 1, 2] : Fin 3 → ℝ) = 2 :=
    le_antisymm (sup'_le _ _ fun j _ => by fin_cases j <;> norm_num)
      (le_sup' (![0, 1, 2] : Fin 3 → ℝ) (mem_univ (2 : Fin 3)))
  have hinf : univ.inf' univ_nonempty (![0, 3] : Fin 2 → ℝ) = 0 :=
    le_antisymm (inf'_le (![0, 3] : Fin 2 → ℝ) (mem_univ (0 : Fin 2)))
      (le_inf' _ _ fun i _ => by fin_cases i <;> norm_num)
  simp only [MathlibExt.GameTheory.OptimisticHedge.dualityGap, hcol, hrow, hsup, hinf, sub_zero]

/-- The transposed game with the players swapped has the same gap `2`, as
`dualityGap_transpose_eq_optimisticHedge` says. -/
example : dualityGap L.transpose (StdSimplex.single (0 : Fin 3)) (StdSimplex.single (0 : Fin 2)) =
    2 := by
  rw [dualityGap_transpose_eq_optimisticHedge, optimisticHedge_dualityGap_L]

/-- Negative control: with the same matrix and the same player order, the row-maximizing gap at
`(0, 0)` is at least `L 1 0 - L 0 0 = 3`, so it is not the `OptimisticHedge` gap `2`. -/
example : dualityGap L (StdSimplex.single (0 : Fin 2)) (StdSimplex.single (0 : Fin 3)) ≠
    MathlibExt.GameTheory.OptimisticHedge.dualityGap L
      ((StdSimplex.single (R := ℝ) (0 : Fin 2)).weights,
        (StdSimplex.single (R := ℝ) (0 : Fin 3)).weights) := by
  rw [optimisticHedge_dualityGap_L]
  intro h
  have := sub_le_dualityGap L (StdSimplex.single (0 : Fin 2)) (StdSimplex.single (0 : Fin 3)) 1 0
  rw [h] at this
  simp only [MathlibExt.GameTheory.CumulativeBestResponse.single_payoff_single] at this
  norm_num [L] at this

end MathlibExtTest.GameTheory.MatrixGameCycling
