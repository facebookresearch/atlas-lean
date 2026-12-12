/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProbabilityMassFunction.Marginal
import MathlibExt.InformationTheory.InformationWithoutGuessingGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

open InformationTheory Real
open scoped BigOperators ENNReal

example : ∃ W : PMF (Bool × Bool),
    0 < finiteMutualInformation W ∧
    ∀ r : Bool → ℝ, (∀ y, r y ∈ Set.Icc (0:ℝ) 1) →
      (1/4 : ℝ) ≤ ∑ y, ((r y)*(W (false,y)).toReal +
        (1-r y)*(W (true,y)).toReal) := by
  obtain ⟨hpos, ⟨W, hp, hleast, hinfo⟩, _⟩ :=
    information_without_guessing_gain.{0} (δ := (1/4:ℝ)) (by norm_num) (by norm_num)
  have hMI : 0 < finiteMutualInformation W := by
    have hprod : 0 < finiteMutualInformation W * log 2 := hinfo ▸ hpos
    exact pos_of_mul_pos_left hprod (log_pos one_lt_two).le
  refine ⟨W, hMI, ?_⟩
  intro r hr
  have ht := hleast.2 ⟨(fun b : Bool => b), rfl⟩
  have hf := hleast.2 ⟨(fun b : Bool => !b), rfl⟩
  rw [PMF.toReal_map_fst_apply, Fintype.sum_bool] at hp
  norm_num [Fintype.sum_bool] at ht hf
  have hmajor (y : Bool) : (W (true,y)).toReal ≤ (W (false,y)).toReal := by
    cases y <;> linarith only [ht, hf, hp]
  calc
    (1/4 : ℝ) = ∑ y : Bool, (W (true,y)).toReal := by
      rwa [Fintype.sum_bool, eq_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro y _
      have h := mul_nonneg (hr y).1 (sub_nonneg.mpr (hmajor y))
      linarith only [h]
