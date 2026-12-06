/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FiniteRateDistortion
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open InformationTheory
open scoped ENNReal NNReal

-- A nonempty source and reconstruction alphabet need not give a feasible channel: the
-- zero distortion function itself cannot meet a strictly negative budget.
example (p : PMF Bool) : finiteRateDistortion p (fun _ (_ : Bool) ↦ 0) (-1) = ⊤ := by
  apply finiteRateDistortion_eq_top_of_infeasible
  intro W
  simp [distortionMean]

-- The bridge to the totalized infimum does not silently discard zero-mass atoms.
example : distortionMean (fun x y : Bool ↦ if x = y then 0 else 1)
    (PMF.pure (false, true)) = 1 := by
  classical
  unfold distortionMean
  rw [Finset.sum_eq_single (false, true)]
  · simp
  · intro xy _ hxy
    simp [PMF.pure_apply, hxy]
  · simp

private noncomputable abbrev fair := PMF.uniformFintype Bool

private def loss (x y : Bool) : ℝ≥0 := if x = y then 0 else 1

private noncomputable abbrev joint (W : Bool → PMF Bool) :=
  fair.bind fun x ↦ (W x).map (Prod.mk x)

private theorem loss_mean (W : Bool → PMF Bool) :
    distortionMean loss (joint W) = (2 : ℝ)⁻¹ * (W false true).toReal +
      (2 : ℝ)⁻¹ * (W true false).toReal := by
  simp [distortionMean, Fintype.sum_prod_type, loss, add_comm, joint, fair, PMF.bind_apply,
    PMF.map_apply, tsum_fintype]

private theorem noiseless (W : Bool → PMF Bool) (h : distortionMean loss (joint W) ≤ 0) :
    W = PMF.pure := by
  rw [loss_mean] at h
  have hf : (W false true).toReal = 0 := by
    linarith [ENNReal.toReal_nonneg (a := W false true),
      ENNReal.toReal_nonneg (a := W true false)]
  have ht : (W true false).toReal = 0 := by
    linarith [ENNReal.toReal_nonneg (a := W false true),
      ENNReal.toReal_nonneg (a := W true false)]
  have hf' : W false true = 0 := (ENNReal.toReal_eq_zero_iff _).mp hf |>.resolve_right
    ((W false).apply_ne_top true)
  have ht' : W true false = 0 := (ENNReal.toReal_eq_zero_iff _).mp ht |>.resolve_right
    ((W true).apply_ne_top false)
  have sums (x : Bool) := (W x).tsum_coe
  simp only [tsum_fintype, Fintype.sum_bool] at sums
  funext x
  ext y
  cases x <;> cases y <;> simp_all [PMF.pure_apply]

private theorem one_bit : finiteMutualInformation (joint PMF.pure) = 1 := by
  let diag : Bool → Bool × Bool := fun x ↦ (x, x)
  have hd : joint PMF.pure = fair.map diag := by
    simp only [joint, PMF.pure_map]; rfl
  have hH : shannonEntropy fair = 1 := by
    norm_num [shannonEntropy, Real.negMulLog, Real.log_inv]
    simp only [one_div, Real.log_inv]
    field_simp [(Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne']
  rw [hd, finiteMutualInformation_eq, PMF.map_comp, PMF.map_comp,
    shannonEntropy_map_of_injective _ _ (fun a b e ↦ congrArg Prod.fst e)]
  change shannonEntropy (fair.map id) + shannonEntropy (fair.map id) - shannonEntropy fair = 1
  rw [PMF.map_id, hH]
  norm_num

-- At zero Hamming distortion, every feasible channel reproduces both input symbols.
-- Taking the actual infimum gives one bit, not zero and not the natural logarithm of two.
example : finiteRateDistortion fair loss 0 = 1 := by
  unfold finiteRateDistortion
  apply le_antisymm
  · refine iInf_le_of_le PMF.pure (iInf_le_of_le (show distortionMean loss (joint PMF.pure) ≤ 0 by
      simp [loss_mean, PMF.pure_apply]) ?_)
    change ENNReal.ofReal (finiteMutualInformation (joint PMF.pure)) ≤ 1
    simp [one_bit]
  · refine le_iInf fun W ↦ le_iInf fun hw ↦ ?_
    have he := noiseless W hw
    subst W
    change 1 ≤ ENNReal.ofReal (finiteMutualInformation (joint PMF.pure))
    simp [one_bit]
