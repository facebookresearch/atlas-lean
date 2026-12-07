/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.IteratedGameMeanDistribution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for mean distributions of the iterated prisoner's dilemma

Concrete memory-one strategies: Tit-for-Tat `(1, 0, 1, 0; 1)`, win-stay lose-shift
`(1, 0, 0, 1; 1)`, AllC `(1, 1, 1, 1; 1)` and AllD `(0, 0, 0, 0; 0)`. AllC against AllD always
ends in `CD`, two nice strategies always cooperate, and the memory-one identity holds against any
co-player.

## References

* C. Hilbe, A. Traulsen and K. Sigmund, "Partners or rivals? Strategies for the iterated
  prisoner's dilemma", Games and Economic Behavior 92 (2015), 41–52, Section 2.
-/

open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.IteratedGameMeanDistribution
open Matrix

namespace DomainsTest.Biology.Ecology.IteratedGameMeanDistribution

/- Tit-for-Tat repeats the co-player's last move: after `DC` (it defected, the co-player
cooperated) it cooperates, after `CD` it defects. -/
private theorem titForTat_coop_after_DC :
    (memoryOne ![1, 0, 1, 0] 1).coop 2 ![0, 2] = 1 := rfl

private theorem titForTat_coop_after_CD :
    (memoryOne ![1, 0, 1, 0] 1).coop 2 ![2, 1] = 0 := rfl

/- Tit-for-Tat and win-stay lose-shift are nice; AllD is not. -/
private theorem titForTat_isNice : IsNice (memoryOne ![1, 0, 1, 0] 1) :=
  (isNice_memoryOne_iff _ _).2 ⟨rfl, rfl⟩

private theorem winStayLoseShift_isNice : IsNice (memoryOne ![1, 0, 0, 1] 1) :=
  (isNice_memoryOne_iff _ _).2 ⟨rfl, rfl⟩

private theorem allD_not_isNice : ¬ IsNice (memoryOne ![0, 0, 0, 0] 0) := by
  rw [isNice_memoryOne_iff]
  norm_num

/- AllC against AllD: the first round is `CD`, and so is the next one, by the Markov chain
`M(p, q)` of the zero-determinant modules. -/
private theorem allC_allD_round_zero :
    outcomeDist (memoryOne ![1, 1, 1, 1] 1) (memoryOne ![0, 0, 0, 0] 0) 0 = ![0, 1, 0, 0] := by
  rw [outcomeDist_memoryOne_zero]
  ext o
  fin_cases o <;> norm_num

private theorem allC_allD_round_one :
    outcomeDist (memoryOne ![1, 1, 1, 1] 1) (memoryOne ![0, 0, 0, 0] 0) 1 = ![0, 1, 0, 0] := by
  rw [outcomeDist_memoryOne_succ, allC_allD_round_zero]
  ext o
  fin_cases o <;> simp [vecMul, dotProduct, Fin.sum_univ_four, markovMatrix, yView]

/- Two nice strategies cooperate in every round, so their discounted mean is `CC`. -/
private theorem titForTat_winStayLoseShift_discountedDist (o : Fin 4) :
    discountedDist (memoryOne ![1, 0, 1, 0] 1) (memoryOne ![1, 0, 0, 1] 1) (1 / 2) o =
      if o = 0 then 1 else 0 :=
  discountedDist_of_isNice titForTat_isNice winStayLoseShift_isNice (by norm_num) (by norm_num) o

/- The discounted mean of any two strategies is a probability vector. -/
private theorem discountedDist_sum_eq_one (σ τ : Strategy) :
    ∑ o, discountedDist σ τ (9 / 10) o = 1 :=
  sum_discountedDist σ τ (by norm_num) (by norm_num)

/- Exchanging the players exchanges `CD` and `DC`. -/
private theorem discountedDist_swap_CD (σ τ : Strategy) :
    discountedDist τ σ (1 / 2) 1 = discountedDist σ τ (1 / 2) 2 := by
  rw [discountedDist_swap]
  rfl

/- The memory-one identity for Tit-for-Tat at `δ = 1/2`, against an arbitrary co-player:
`(δ p - g₀) · v = -(1 - δ)`. -/
private theorem titForTat_identity (τ : Strategy) :
    pTilde ((1 / 2 : ℝ) • ![1, 0, 1, 0]) ⬝ᵥ discountedDist (memoryOne ![1, 0, 1, 0] 1) τ (1 / 2) =
      -(1 / 2) := by
  rw [pTilde_smul_dotProduct_discountedDist _ _ τ (by norm_num) (by norm_num)]
  norm_num

end DomainsTest.Biology.Ecology.IteratedGameMeanDistribution
