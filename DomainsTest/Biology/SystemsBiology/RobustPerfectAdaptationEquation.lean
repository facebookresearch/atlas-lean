/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RobustPerfectAdaptationEquation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.NormNum

/-! # A two-node affine branch with a parameter-dependent set point -/

noncomputable section

open RobustPerfectAdaptation Matrix

private abbrev State := Fin 2 → ℝ

private def drive : ℝ →L[ℝ] State :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 1)

private def rateLinear : (State × ℝ) →L[ℝ] State :=
  drive.comp (ContinuousLinearMap.snd ℝ State ℝ) - ContinuousLinearMap.fst ℝ State ℝ

private theorem rateDerivative (c : ℝ) (x : State × ℝ) :
    fderiv ℝ (fun p => rateLinear p + Pi.single 1 c) x = rateLinear := by
  rw [fderiv_add_const]
  exact rateLinear.hasFDerivAt.fderiv

-- The first node relaxes to the stimulus and the second to `c`.
private def affineBranch (c : ℝ) : EquilibriumBranch (0 : Fin 2) Set.univ where
  rates p := rateLinear p + Pi.single 1 c
  state s := drive s + Pi.single 1 c
  isOpen := isOpen_univ
  steady s _ := by simp [rateLinear]
  stateDiff s _ := drive.differentiableAt.add_const _
  ratesDiff s _ := rateLinear.differentiableAt.add_const _
  singleInput s _ k hk := by
    rw [rateDerivative]
    simp [rateLinear, drive, Pi.single_eq_of_ne hk]

private theorem branchDerivative (c s : ℝ) :
    fderiv ℝ (affineBranch c).rates ((affineBranch c).state s, s) = rateLinear :=
  rateDerivative c _

private theorem gain_eq_one (c s : ℝ) : (affineBranch c).inputGain s = 1 := by
  rw [EquilibriumBranch.inputGain, branchDerivative]
  simp [rateLinear, drive]

private theorem jacobian_eq_neg_one (c s : ℝ) : (affineBranch c).jacobian s = -1 := by
  ext j k
  rw [EquilibriumBranch.jacobian, LinearMap.toMatrix'_apply, branchDerivative]
  simp [rateLinear, Matrix.one_apply, Pi.single_apply, eq_comm]

-- All gains and determinants are nonzero. Set points may differ across the parameter family.
example : ∀ c s : ℝ, s ∈ Set.univ →
    (((affineBranch c).jacobian s).submatrix (0 : Fin 2).succAbove (1 : Fin 2).succAbove).det = 0 ∧
      ((affineBranch c).jacobian s).det ≠ 0 := by
  apply EquilibriumBranch.rpa_equation affineBranch (1 : Fin 2)
  · simp [gain_eq_one]
  · intro c s _
    rw [jacobian_eq_neg_one]
    simpa using (Matrix.isHurwitz_smul_one (ι := Fin 2) (c := -1) (by norm_num))
  · intro c
    exact ⟨c, fun s _ => by simp [affineBranch, drive]⟩

-- Choosing the input itself as the output instead gives nonzero sensitivity.
example (c s : ℝ) : deriv (fun t => (affineBranch c).state t 0) s = 1 := by
  have hfun : (fun t => (affineBranch c).state t 0) = id := by
    funext t; simp [affineBranch, drive]
  rw [hfun, deriv_id]
