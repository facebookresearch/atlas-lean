/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce

import Mathlib.Probability.ProbabilityMassFunction.Monad
import MathlibExt.Analysis.SpecialFunctions.LogSumExp

/-!
# Bradley–Terry and Plackett–Luce model tests

Checks of `bradleyTerry`, `FollowsBradleyTerry`, `plackettLuce`, `bradleyTerryLoss` and
`bradleyTerryPopulationLoss` on small cases: equal rewards give the preference `1 / 2`, a reward
gap of `log 3` gives `3 / 4`; a constant preference `1 / 2` follows the Bradley–Terry model, while
a deterministic preference and a constant preference `1 / 3` do not; the zero reward gives each of
the six rankings of three responses the weight `1 / 6`; the two rankings of two responses have the
Bradley–Terry preferences of the two orders as their weights; a dataset of one comparison has the
loss `softplus (r (x, y_l) - r (x, y_w))`; and point masses reduce the population loss to one term.
-/

namespace Cslib.MachineLearning

open Real

-- Equal rewards give the preference `1 / 2`.
example (c : ℝ) (y₁ y₂ : Bool) : bradleyTerry (fun _ : Unit × Bool => c) () y₁ y₂ = 1 / 2 := by
  rw [bradleyTerry_eq_sigmoid, sub_self, sigmoid_zero]
  norm_num

-- A reward gap of `log 3` gives the preference `3 / 4`.
example :
    bradleyTerry (fun p : Unit × Bool => if p.2 then Real.log 3 else 0) () true false = 3 / 4 := by
  simp only [bradleyTerry, ↓reduceIte, Bool.false_eq_true, exp_zero,
    exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

-- The constant preference `1 / 2` follows the Bradley–Terry model, with the zero reward.
example : FollowsBradleyTerry (fun (_ : Unit) (_ _ : Bool) => (1 / 2 : ℝ)) := by
  refine ⟨fun _ => 0, ?_⟩
  funext x y₁ y₂
  rw [bradleyTerry_eq_sigmoid, sub_self, sigmoid_zero]
  norm_num

-- A deterministic preference does not follow the Bradley–Terry model: its value `1` is not in
-- `(0, 1)`.
example : ¬ FollowsBradleyTerry
    (fun (_ : Unit) (y₁ y₂ : Bool) => if y₁ = y₂ then (1 / 2 : ℝ) else if y₁ then 1 else 0) := by
  intro h
  have := (h.mem_Ioo () true false).2
  simp at this

-- Nor does the constant preference `1 / 3`, whose two orders do not add up to `1`.
example : ¬ FollowsBradleyTerry (fun (_ : Unit) (_ _ : Bool) => (1 / 3 : ℝ)) := by
  intro h
  have := h.add_swap () true false
  norm_num at this

-- The zero reward gives each of the six rankings of three responses the weight `1 / 6`.
example (y : Fin 3 → Bool) (τ : Equiv.Perm (Fin 3)) :
    plackettLuce (fun _ : Unit × Bool => (0 : ℝ)) () y τ = 1 / 6 := by
  simp only [plackettLuce, exp_zero, Finset.sum_const, Fin.card_Ici, nsmul_eq_mul, mul_one,
    Fin.prod_univ_three]
  norm_num

-- The Plackett–Luce weights of the six rankings of three responses sum to `1`.
example (r : Unit × Bool → ℝ) (y : Fin 3 → Bool) :
    ∑ τ : Equiv.Perm (Fin 3), plackettLuce r () y τ = 1 :=
  sum_plackettLuce r () y

-- With two responses, the identity ranking has the Bradley–Terry preference of `y 0` over `y 1`
-- as its weight, and the swap that of `y 1` over `y 0`.
example (r : Unit × Bool → ℝ) (y : Fin 2 → Bool) :
    plackettLuce r () y 1 = bradleyTerry r () (y 0) (y 1) := by
  rw [plackettLuce_two]
  rfl

example (r : Unit × Bool → ℝ) (y : Fin 2 → Bool) :
    plackettLuce r () y (Equiv.swap 0 1) = bradleyTerry r () (y 1) (y 0) := by
  rw [plackettLuce_two, Equiv.swap_apply_left, Equiv.swap_apply_right]

-- A dataset of one comparison, in which `true` was preferred to `false`, has the loss
-- `softplus (r ((), false) - r ((), true))`.
example (r : Unit × Bool → ℝ) :
    bradleyTerryLoss r ![((), true, false)] = softplus (r ((), false) - r ((), true)) := by
  rw [bradleyTerryLoss_eq_sum, Fin.sum_univ_one, Nat.cast_one, div_one, neg_log_sigmoid,
    neg_sub]
  rfl

-- A constant reward has the loss `log 2` on every dataset.
example (c : ℝ) {N : ℕ} [NeZero N] (D : Fin N → Unit × Bool × Bool) :
    bradleyTerryLoss (fun _ => c) D = Real.log 2 := by
  simp only [bradleyTerryLoss, sub_self, sigmoid_zero, Finset.expect_const Finset.univ_nonempty,
    Real.log_inv, neg_neg]

-- Point masses reduce the population loss to one term, `p () true true * log 2`.
example (p : Unit → Bool → Bool → ℝ) (r : Unit × Bool → ℝ) :
    bradleyTerryPopulationLoss (PMF.pure ()) (fun _ => PMF.pure true) p r =
      p () true true * Real.log 2 := by
  simp [bradleyTerryPopulationLoss, PMF.pure_apply, Real.log_inv]

end Cslib.MachineLearning
