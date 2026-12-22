/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AssociationTests.ScaleInteractionSign
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for sign-consistent interactions under convex rescaling
-/

open Finset Domains.Biology.StatisticalGenetics.AssociationTests.ScaleInteractionSign

-- With `φ(y) = y²` (so `φ'' = 2`) the two-point interaction is exactly `2 α β` and the exposure
-- coefficient is `2 μ α`: at `μ = 0, α = β = 1`, `γ = 2`; at `μ = α = β = 1`, `α^φ = 2`.
example : cTwo (fun y => y ^ 2) 0 1 1 = 2 := by unfold cTwo; norm_num
example : cTwo (fun y => y ^ 2) 5 1 1 = 2 := by unfold cTwo; norm_num
example : aTwo (fun y => y ^ 2) 1 1 1 = 2 := by unfold aTwo; norm_num

-- The product-law moment on `G, E ∈ {−1, 1}` with weights `1/2` is the two-point coefficient.
example : gammaNum (fun y => y ^ 2) 0 1 1 univ (fun _ : Fin 2 => (1 / 2 : ℝ)) ![-1, 1] univ
    (fun _ : Fin 2 => (1 / 2 : ℝ)) ![-1, 1] = 2 := by
  simp [gammaNum, Fin.sum_univ_two]; norm_num

-- The saturated fit in the cell `e = 1, g = −1`.
example : (fun y : ℝ => y ^ 2) (0 + 1 * 1 + 1 * -1) =
    mTwo (fun y => y ^ 2) 0 1 1 + aTwo (fun y => y ^ 2) 0 1 1 * 1 +
      bTwo (fun y => y ^ 2) 0 1 1 * -1 + cTwo (fun y => y ^ 2) 0 1 1 * (-1 * 1) :=
  twoPoint_fit (fun y : ℝ => y ^ 2) 0 1 1 (e := 1) (g := -1) (Or.inl rfl) (Or.inr rfl)

-- Centring matters: without `∑ p x = 0`, a monotone (constant) `f = −1` at `x = 1` gives `−1 < 0`.
example : (∑ _i ∈ (univ : Finset (Fin 1)), (1 : ℝ) * (fun _ : ℝ => (-1 : ℝ)) 1 * 1) < 0 := by
  simp

-- The exponential transformation: the interaction sign follows the product of the effect signs.
example : 0 < cTwo Real.exp 0 1 1 := cTwo_pos strictConvexOn_exp 0 one_pos one_pos

example : cTwo Real.exp 0 1 (-1) < 0 := by
  rw [cTwo_neg_beta]; exact neg_neg_of_pos (cTwo_pos strictConvexOn_exp 0 one_pos one_pos)

example : 0 < cTwo Real.exp 0 1 (-1) ↔ 0 < aTwo Real.exp 0 1 (-1) * bTwo Real.exp 0 1 (-1) :=
  twoPoint_sign_rule strictConvexOn_exp Real.exp_strictMono 0 one_ne_zero (by norm_num)

-- The finite-law theorem for `exp` and the concave `−exp`.
example : 0 ≤ gammaNum Real.exp 0 1 2 univ (fun _ : Fin 2 => (1 / 2 : ℝ)) ![-1, 1] univ
    (fun _ : Fin 2 => (1 / 2 : ℝ)) ![-1, 1] :=
  gammaNum_nonneg convexOn_exp 0 (by norm_num) (by norm_num) _ _ _ _ _ _
    (fun _ _ => by norm_num) (by simp [Fin.sum_univ_two]) (fun _ _ => by norm_num)
    (by simp [Fin.sum_univ_two])

example : gammaNum (-Real.exp) 0 1 2 univ (fun _ : Fin 2 => (1 / 2 : ℝ)) ![-1, 1] univ
    (fun _ : Fin 2 => (1 / 2 : ℝ)) ![-1, 1] ≤ 0 :=
  gammaNum_nonpos_of_concave convexOn_exp.neg 0 (by norm_num) (by norm_num) _ _ _ _ _ _
    (fun _ _ => by norm_num) (by simp [Fin.sum_univ_two]) (fun _ _ => by norm_num)
    (by simp [Fin.sum_univ_two])

-- Unequal weights and nonunit scales: `G ∈ {−1, 2}` with weights `(2/3, 1/3)`, `E ∈ {−1, 3}` with
-- weights `(3/4, 1/4)`, `φ(y) = y²`, `μ = 2`, `α = 1`, `β = 2`. The moments are
-- `(alphaNum, betaNum, gammaNum) = (18, 24, 24)`; with `Var E = 3`, `Var G = 2` the projections
-- are `(6, 12, 4)`. Swapping the two laws or using uniform weights changes these values.
example : alphaNum (fun y => y ^ 2) 2 1 2 univ ![2 / 3, 1 / 3] ![-1, 2] univ ![3 / 4, 1 / 4]
    ![-1, 3] = 18 := by
  simp [alphaNum, Fin.sum_univ_two]; norm_num

example : betaNum (fun y => y ^ 2) 2 1 2 univ ![2 / 3, 1 / 3] ![-1, 2] univ ![3 / 4, 1 / 4]
    ![-1, 3] = 24 := by
  simp [betaNum, Fin.sum_univ_two]; norm_num

example : gammaNum (fun y => y ^ 2) 2 1 2 univ ![2 / 3, 1 / 3] ![-1, 2] univ ![3 / 4, 1 / 4]
    ![-1, 3] = 24 := by
  simp [gammaNum, Fin.sum_univ_two]; norm_num

-- The weak inequality can be an equality: for the (convex, strictly increasing) identity the
-- interaction vanishes while the main effect is positive.
example : cTwo (fun y => y) 0 1 1 = 0 ∧ aTwo (fun y => y) 0 1 1 = 1 := by
  unfold cTwo aTwo; constructor <;> norm_num
