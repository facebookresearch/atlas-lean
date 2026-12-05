/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.CrosstalkConcurrentGames
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for stationary cooperation under crosstalk

Two networks satisfy the source's assumptions: the complete graph on three players, where each
pair meets with probability `1/3`, and the cycle on four players, where neighbours meet with
probability `1/4` and the two pairs of opposite players never meet. In both, `∑_{i<j} w i j = 1`
and every player takes part in some interaction.

On the complete graph, player 0 uses generous Tit-for-Tat `(1, 1/2)`, player 1 uses `(1/2, 0)`
and player 2 uses Tit-for-Tat `(1, 0)`; all diagonal entries of the states below are `0`. Without
crosstalk the pairs decouple, and the state `yK₀` with `y₀₁ = 2/3`, `y₁₀ = 1/3`, `y₀₂ = y₂₀ = 1`
and `y₁₂ = y₂₁ = 0` is a steady state. With crosstalk rate `1/2`, the state `yK` with
`y₀₁ = 47/72`, `y₀₂ = 59/72`, `y₁₀ = 25/72`, `y₁₂ = 13/72`, `y₂₀ = 7/9` and `y₂₁ = 2/9`, whose
average states are `53/72`, `19/72` and `1/2`, is a steady state, with `y₁₂` and `y₂₁` positive.
With crosstalk rate `1/2`, neither `yK₀` nor the state in which nobody cooperates is a steady
state. The system has `6 = 3 · 2` equations.

On the cycle, player 0 uses generous Tit-for-Tat `(1, 1/2)`, players 1 and 2 use Tit-for-Tat
`(1, 0)` and player 3 always defects, `(0, 0)`; the crosstalk rate is `1/2`. A state with
`y₀₁ = 31/38`, `y₀₃ = 1/2`, `y₁₀ = 14/19`, `y₁₂ = 6/19`, `y₂₁ = 8/19` and `y₂₃ = y₃₀ = y₃₂ = 0`
is a steady state whatever its entries at the opposite pairs and on the diagonal, which the
recursion never changes. The system has `8` equations, not `4 · 3 = 12`.

## References

* J. G. Reiter, C. Hilbe, D. G. Rand, K. Chatterjee and M. A. Nowak, "Crosstalk in concurrent
  repeated games impedes direct reciprocity and requires stronger levels of forgiveness",
  Nature Communications 9 (2018), 555, Methods, Eqs. (1) and (2), and the complete graph and the
  cycle given there as examples of population structures.
-/

open Finset
open Domains.Biology.Ecology.CrosstalkConcurrentGames

namespace DomainsTest.Biology.Ecology.CrosstalkConcurrentGames

/-! ### The complete graph on three players -/

/- Each pair of distinct players meets with probability `1/3`. -/
private noncomputable def wK : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 0 else 1 / 3

private noncomputable def pK : Fin 3 → ℝ := ![1, 1 / 2, 1]

private noncomputable def qK : Fin 3 → ℝ := ![1 / 2, 0, 0]

/- A steady state without crosstalk; the diagonal entries are `0`. -/
private noncomputable def yK₀ : Fin 3 → Fin 3 → ℝ :=
  ![![0, 2 / 3, 1], ![1 / 3, 0, 0], ![1, 0, 0]]

/- A steady state with crosstalk rate `1/2`; the diagonal entries are `0`. -/
private noncomputable def yK : Fin 3 → Fin 3 → ℝ :=
  ![![0, 47 / 72, 59 / 72], ![25 / 72, 0, 13 / 72], ![7 / 9, 2 / 9, 0]]

private theorem wK_nonneg : ∀ i j, 0 ≤ wK i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [wK]

private theorem wK_symm : ∀ i j, wK i j = wK j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [wK]

private theorem wK_diag : ∀ i, wK i i = 0 := by
  intro i
  simp [wK]

/- The source's normalization `∑_{i<j} w i j = 1`, and `w̄ i = 2/3 > 0` for every player. -/
private theorem wK_model :
    (∑ i, ∑ j, if i < j then wK i j else 0) = 1 ∧ ∀ i, ∑ j, wK i j = 2 / 3 := by
  refine ⟨?_, fun i => ?_⟩
  · simp [Fin.sum_univ_three, wK]
    norm_num
  · fin_cases i <;> simp [Fin.sum_univ_three, wK] <;> norm_num

private theorem averageState_yK :
    averageState wK yK = ![53 / 72, 19 / 72, 1 / 2] := by
  funext i
  fin_cases i <;> simp [averageState_eq_sum, Fin.sum_univ_three, wK, yK] <;> norm_num

/- Checked entry by entry, without the theorem: `yK` is a steady state with crosstalk `1/2`. -/
private theorem yK_steady : crosstalkStep wK (1 / 2) pK qK yK (averageState wK yK) = yK := by
  rw [averageState_yK]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [crosstalkStep, wK, pK, qK, yK] <;> norm_num

/- Hence, by item 1, `yK` solves the linear system with crosstalk `1/2`. -/
private theorem yK_solves : SolvesCrosstalkSystem wK (1 / 2) pK qK yK :=
  ((crosstalk_stationary_cooperation (1 / 2) pK qK wK_nonneg wK_symm wK_diag).1 yK).1 yK_steady

/- Without crosstalk the system decouples into pairs; checked equation by equation, `yK₀` solves
it, so it is a steady state by item 1. -/
private theorem yK₀_solves : SolvesCrosstalkSystem wK 0 pK qK yK₀ := by
  intro i j hij _
  fin_cases i <;> fin_cases j <;> simp [pK, qK, yK₀] at hij ⊢ <;> norm_num

private theorem yK₀_steady : crosstalkStep wK 0 pK qK yK₀ (averageState wK yK₀) = yK₀ :=
  ((crosstalk_stationary_cooperation 0 pK qK wK_nonneg wK_symm wK_diag).1 yK₀).2 yK₀_solves

/- With crosstalk `1/2`, the recursion moves `y₀₂` of `yK₀` from `1` to `23/24`. -/
private theorem crosstalkStep_yK₀_zero_two :
    crosstalkStep wK (1 / 2) pK qK yK₀ (averageState wK yK₀) 0 2 = 23 / 24 := by
  simp [crosstalkStep, averageState_eq_sum, Fin.sum_univ_three, wK, pK, qK, yK₀]
  norm_num

private theorem yK₀_not_steady :
    crosstalkStep wK (1 / 2) pK qK yK₀ (averageState wK yK₀) ≠ yK₀ := by
  intro h
  have h02 := congrFun (congrFun h 0) 2
  rw [crosstalkStep_yK₀_zero_two] at h02
  norm_num [yK₀] at h02

/- So, by item 1, `yK₀` does not solve the system with crosstalk `1/2`. -/
private theorem yK₀_not_solves : ¬ SolvesCrosstalkSystem wK (1 / 2) pK qK yK₀ := fun h =>
  yK₀_not_steady
    (((crosstalk_stationary_cooperation (1 / 2) pK qK wK_nonneg wK_symm wK_diag).1 yK₀).2 h)

/- Nobody cooperating is no steady state: the recursion moves `y₀₁` from `0` to `1/6`. -/
private theorem zero_not_steady :
    crosstalkStep wK (1 / 2) pK qK 0 (averageState wK 0) ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [crosstalkStep, averageState_eq_sum, wK, pK, qK] at h01
  norm_num at h01

/- On the complete graph the system has `3 · 2 = 6` equations, by item 5. -/
private theorem wK_card :
    #{ij ∈ (univ : Finset (Fin 3)).offDiag | 0 < wK ij.1 ij.2} = 3 * (3 - 1) :=
  (crosstalk_stationary_cooperation 0 pK qK wK_nonneg wK_symm wK_diag).2.2.2.2.2
    fun i j hij => by simp [wK, hij]

/-! ### The cycle on four players -/

/- Neighbours on the cycle `0 - 1 - 2 - 3 - 0` meet with probability `1/4`; the opposite pairs
`{0, 2}` and `{1, 3}` never meet. -/
private noncomputable def wC : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1 / 4, 0, 1 / 4], ![1 / 4, 0, 1 / 4, 0], ![0, 1 / 4, 0, 1 / 4], ![1 / 4, 0, 1 / 4, 0]]

private noncomputable def pC : Fin 4 → ℝ := ![1, 1, 1, 0]

private noncomputable def qC : Fin 4 → ℝ := ![1 / 2, 0, 0, 0]

/- A steady state with crosstalk rate `1/2`, with `0` at the opposite pairs and on the diagonal. -/
private noncomputable def yC : Fin 4 → Fin 4 → ℝ :=
  ![![0, 31 / 38, 0, 1 / 2], ![14 / 19, 0, 6 / 19, 0], ![0, 8 / 19, 0, 0], ![0, 0, 0, 0]]

/- The same state with other values at the opposite pairs and on the diagonal. -/
private noncomputable def yC' : Fin 4 → Fin 4 → ℝ :=
  ![![5, 31 / 38, 1, 1 / 2], ![14 / 19, 0, 6 / 19, 1 / 2], ![1 / 3, 8 / 19, -1, 0],
    ![0, 1, 0, 0]]

private theorem wC_nonneg : ∀ i j, 0 ≤ wC i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [wC]

private theorem wC_symm : ∀ i j, wC i j = wC j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [wC]

private theorem wC_diag : ∀ i, wC i i = 0 := by
  intro i
  fin_cases i <;> simp [wC]

/- The source's normalization `∑_{i<j} w i j = 1`, and `w̄ i = 1/2 > 0` for every player. -/
private theorem wC_model :
    (∑ i, ∑ j, if i < j then wC i j else 0) = 1 ∧ ∀ i, ∑ j, wC i j = 1 / 2 := by
  refine ⟨?_, fun i => ?_⟩
  · simp [Fin.sum_univ_four, wC]
    norm_num
  · fin_cases i <;> simp [Fin.sum_univ_four, wC] <;> norm_num

private theorem averageState_yC :
    averageState wC yC = ![25 / 38, 10 / 19, 4 / 19, 0] := by
  funext i
  fin_cases i <;> simp [averageState_eq_sum, Fin.sum_univ_four, wC, yC] <;> norm_num

private theorem averageState_yC' :
    averageState wC yC' = ![25 / 38, 10 / 19, 4 / 19, 0] := by
  funext i
  fin_cases i <;> simp [averageState_eq_sum, Fin.sum_univ_four, wC, yC'] <;> norm_num

/- Checked entry by entry: `yC` is a steady state with crosstalk `1/2`. -/
private theorem yC_steady : crosstalkStep wC (1 / 2) pC qC yC (averageState wC yC) = yC := by
  rw [averageState_yC]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [crosstalkStep, wC, pC, qC, yC] <;> norm_num

/- Checked entry by entry: so is `yC'`, which differs from `yC` only where `w i j = 0`. -/
private theorem yC'_steady : crosstalkStep wC (1 / 2) pC qC yC' (averageState wC yC') = yC' := by
  rw [averageState_yC']
  funext i j
  fin_cases i <;> fin_cases j <;> simp [crosstalkStep, wC, pC, qC, yC'] <;> norm_num

private theorem yC_agree : ∀ i j, wC i j ≠ 0 → yC i j = yC' i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [wC, yC, yC'] at hij ⊢

/- By item 3, every state that agrees with `yC` at the pairs that meet is a steady state, whatever
its entries at the opposite pairs and on the diagonal; this gives `yC'_steady` again. -/
private theorem steady_of_agree_yC (y : Fin 4 → Fin 4 → ℝ)
    (hy : ∀ i j, wC i j ≠ 0 → yC i j = y i j) :
    crosstalkStep wC (1 / 2) pC qC y (averageState wC y) = y :=
  ((crosstalk_stationary_cooperation (1 / 2) pC qC wC_nonneg wC_symm wC_diag).2.2.1 yC y
    hy).1 yC_steady

private theorem yC'_steady_of_yC :
    crosstalkStep wC (1 / 2) pC qC yC' (averageState wC yC') = yC' :=
  steady_of_agree_yC yC' yC_agree

/- By item 4, `yC'` solves the linear system, as `yC` does by item 1. -/
private theorem yC'_solves : SolvesCrosstalkSystem wC (1 / 2) pC qC yC' :=
  ((crosstalk_stationary_cooperation (1 / 2) pC qC wC_nonneg wC_symm wC_diag).2.2.2.1 yC yC'
    yC_agree).1
    (((crosstalk_stationary_cooperation (1 / 2) pC qC wC_nonneg wC_symm wC_diag).1 yC).1
      yC_steady)

/- By item 2, the recursion never changes the state of player 0 towards player 2, whatever the
states and previous co-player states; directly, `crosstalkStep` at `(0, 2)` returns `y 0 2`. -/
private theorem crosstalkStep_wC_zero_two (γ : ℝ) (p q : Fin 4 → ℝ) (y : Fin 4 → Fin 4 → ℝ)
    (z : Fin 4 → ℝ) : crosstalkStep wC γ p q y z 0 2 = y 0 2 :=
  (crosstalk_stationary_cooperation γ p q wC_nonneg wC_symm wC_diag).2.1 0 2 (by simp [wC]) y z

private theorem crosstalkStep_wC_zero_two' (γ : ℝ) (p q : Fin 4 → ℝ) (y : Fin 4 → Fin 4 → ℝ)
    (z : Fin 4 → ℝ) : crosstalkStep wC γ p q y z 0 2 = y 0 2 := by
  simp [crosstalkStep, wC]

/- The ordered pairs of distinct players that meet are the eight ordered pairs of neighbours. -/
private theorem wC_pairs :
    ({ij ∈ (univ : Finset (Fin 4)).offDiag | 0 < wC ij.1 ij.2} : Finset (Fin 4 × Fin 4)) =
      {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 0), (0, 3)} := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [wC]

private theorem wC_card : #{ij ∈ (univ : Finset (Fin 4)).offDiag | 0 < wC ij.1 ij.2} = 8 := by
  rw [wC_pairs]
  rfl

/- So the system has `8` equations, fewer than `4 · 3 = 12`; by item 5, not every pair meets. -/
private theorem wC_card_ne :
    #{ij ∈ (univ : Finset (Fin 4)).offDiag | 0 < wC ij.1 ij.2} ≠ 4 * (4 - 1) := by
  rw [wC_card]
  norm_num

private theorem wC_not_all_meet : ¬ ∀ i j, i ≠ j → 0 < wC i j := fun h =>
  wC_card_ne ((crosstalk_stationary_cooperation 0 pC qC wC_nonneg wC_symm wC_diag).2.2.2.2.2 h)

end DomainsTest.Biology.Ecology.CrosstalkConcurrentGames
