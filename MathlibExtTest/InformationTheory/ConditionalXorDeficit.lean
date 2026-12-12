/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConditionalXorDeficit

open InformationTheory InformationTheory.ConditionalXorDeficit Real

-- The flag is false with probability 1/8, in which case the bit is deterministically false.
-- With the other 7/8 of the mass the bit is fair. Thus some posteriors are far from fair.
private noncomputable def mass (x : Bool × Bool) : ℝ :=
  if x.1 then 7 / 16 else if x.2 then 0 else 1 / 8
private lemma nn (x : Bool × Bool) : 0 ≤ mass x := by unfold mass; split_ifs <;> norm_num
private noncomputable def P : PMF (Bool × Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (mass x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ nn x), Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool, mass])
private lemma pm (x : Bool × Bool) : (P x).toReal = mass x := ENNReal.toReal_ofReal (nn x)

-- Two independent draws have a deterministic XOR only if both flags are false. The actual
-- conditional XOR deficit is exactly the square of the parent deficit, here 1/64.
example : 1 - finiteConditionalEntropy P = 1 / 8 ∧
    1 - finiteConditionalEntropy (xorLaw P P) = (1 - finiteConditionalEntropy P)^2 := by
  have hz : deficit 0 = 1 := by simp [deficit]
  have hh : deficit (1 / 2) = 0 := by simp [deficit, div_self (log_pos one_lt_two).ne']
  have a : 1 - finiteConditionalEntropy P = 1 / 8 := by
    rw [parent_average]; simp only [PMF.toReal_map_fst_apply, Fintype.sum_bool, pm]
    norm_num [mass, hz, hh]
  refine ⟨a, ?_⟩
  rw [joint_average, a]
  simp only [PMF.toReal_map_fst_apply, Fintype.sum_bool, pm]
  norm_num [mass, hz, hh]

-- A null conditioning row does not create another contribution to the mean.
example : 1 - finiteConditionalEntropy (PMF.pure (true, false)) = 1 := by
  rw [parent_average]; simp only [PMF.toReal_map_fst_apply, Fintype.sum_bool]
  norm_num [PMF.pure_apply, deficit]
