/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProbabilityMassFunction.Marginal
import MathlibExt.InformationTheory.InformationWithoutGuessingGain
import MathlibExt.InformationTheory.MutualInformation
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
    have hprod : 0 < finiteMutualInformation W * log 2 := by
      rw [← mutualInfo_eq_finiteMutualInformation, hinfo]; exact hpos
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

-- The attaining experiment at `δ = 1/4` has exactly this mutual information in nats.
example : ∃ W : PMF (Bool × Bool), ((W.map Prod.fst) true).toReal = 1/4 ∧
    mutualInfo W = binEntropy (1/4) - log 2 / 2 := by
  obtain ⟨-, ⟨W, hp, -, hinfo⟩, -⟩ :=
    information_without_guessing_gain.{0} (δ := (1/4:ℝ)) (by norm_num) (by norm_num)
  exact ⟨W, hp, by rw [hinfo]; ring⟩

-- A constant observation with prior `1/4` satisfies the hypotheses of the universal bound.
private noncomputable def constLaw : PMF (Bool × Unit) :=
  PMF.ofFintype (fun z => ENNReal.ofReal (if z.1 then 1/4 else 3/4)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => by split_ifs <;> norm_num)]
    norm_num [Fintype.sum_prod_type])

example : mutualInfo constLaw ≤ binEntropy (1/4) - 2 * (1/4) * log 2 := by
  obtain ⟨-, -, hbound⟩ :=
    information_without_guessing_gain.{0} (δ := (1/4:ℝ)) (by norm_num) (by norm_num)
  have ht : (constLaw (true, ())).toReal = 1/4 := by
    simp only [constLaw, PMF.ofFintype_apply, ite_true]
    exact ENNReal.toReal_ofReal (by norm_num)
  have hf : (constLaw (false, ())).toReal = 3/4 := by
    simp only [constLaw, PMF.ofFintype_apply, Bool.false_eq_true, ite_false]
    exact ENNReal.toReal_ofReal (by norm_num)
  refine hbound Unit constLaw ?_ ?_
  · rw [PMF.toReal_map_fst_apply]; simp [ht]
  · intro g
    cases h : g ()
    · simp [h, ht]
    · simp [h, hf]; norm_num
