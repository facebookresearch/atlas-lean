/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ZeroDeterminantStrategyEqualizerScore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for a zero-determinant payoff relation

When Y always defects and X cooperates except after mutual defection, both `CD` and `DD`
are absorbing. In `CD`, the players' respective payoffs are `5` and `2`, so the linear
combination with coefficients `1/3`, `2/3` and constant `-3` vanishes.
-/

open Matrix
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet
open Domains.Biology.Ecology.ZeroDeterminantStrategyEqualizerScore
open Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals

private noncomputable def p : Fin 4 → ℝ := ![1, 1, 1, 0]
private noncomputable def q : Fin 4 → ℝ := ![0, 0, 0, 0]

private theorem hp : IsStrategy p := by
  apply isStrategy_iff_bounds.mpr
  constructor <;> intro i <;> fin_cases i <;> norm_num [p]

private theorem hq : IsStrategy q := by
  apply isStrategy_iff_bounds.mpr
  constructor <;> intro i <;> fin_cases i <;> norm_num [q]

private theorem stationary_cd : IsStationary (markovMatrix p q) ![0, 1, 0, 0] := by
  refine isStationary_iff.mpr ⟨funext fun i => ?_, fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [vecMul, dotProduct, Fin.sum_univ_four, markovMatrix_apply, p, q]
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_four]

private theorem stationary_dd : IsStationary (markovMatrix p q) ![0, 0, 0, 1] := by
  refine isStationary_iff.mpr ⟨funext fun i => ?_, fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [vecMul, dotProduct, Fin.sum_univ_four, markovMatrix_apply, p, q]
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_four]

-- The two stationary distributions disagree on the probability of CD, so the
-- denominator in the determinant formula must vanish.
example : pdDet p q 1 = 0 := by
  by_contra h
  have hcd := dotProduct_eq_div_pdDet hp hq stationary_cd h ![0, 1, 0, 0]
  have hdd := dotProduct_eq_div_pdDet hp hq stationary_dd h ![0, 1, 0, 0]
  have h' := hcd.trans hdd.symm
  norm_num [dotProduct, Fin.sum_univ_four] at h'

-- Independently compute both stationary payoffs and their affine combination.
example :
    (![0, 1, 0, 0] : Fin 4 → ℝ) ⬝ᵥ payoffX 3 5 2 3 = 5 ∧
    (![0, 1, 0, 0] : Fin 4 → ℝ) ⬝ᵥ payoffY 3 5 2 3 = 2 ∧
    (1 / 3 : ℝ) * (![0, 1, 0, 0] ⬝ᵥ payoffX 3 5 2 3) +
      (2 / 3 : ℝ) * (![0, 1, 0, 0] ⬝ᵥ payoffY 3 5 2 3) - 3 = 0 := by
  norm_num [dotProduct, Fin.sum_univ_four, payoffX_apply_one, payoffY_eq_vec]

-- The public relation applies with the concrete strategies despite the vanishing denominator.
example :
    (1 / 3 : ℝ) * (![0, 1, 0, 0] ⬝ᵥ payoffX 3 5 2 3) +
      (2 / 3 : ℝ) * (![0, 1, 0, 0] ⬝ᵥ payoffY 3 5 2 3) - 3 = 0 := by
  rw [sub_eq_add_neg]
  refine zeroDeterminant_linear_relation hp ?_ hq stationary_cd
  funext i
  fin_cases i
  · change pTilde p (0 : Fin 4) = _
    rw [pTilde_apply_of_lt_two p 0 (by decide)]
    norm_num [p, payoffX_apply_zero, payoffY_eq_vec]
  · change pTilde p (1 : Fin 4) = _
    rw [pTilde_apply_of_lt_two p 1 (by decide)]
    norm_num [p, payoffX_apply_one, payoffY_eq_vec]
  · change pTilde p (2 : Fin 4) = _
    rw [pTilde_apply_of_two_le p 2 (by decide)]
    norm_num [p, payoffX_apply_two, payoffY_eq_vec]
  · change pTilde p (3 : Fin 4) = _
    rw [pTilde_apply_of_two_le p 3 (by decide)]
    norm_num [p, payoffX_apply_three, payoffY_eq_vec]
