/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Mechanics.ZeroingCBFRobustness
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for zeroing control barrier robustness

For the scalar system with drift `-2x`, unit input map, zero feedback and constant disturbance
`-1`, the enlargement is `1/2`. The public theorem yields the inverse identity, vanishing
enlargement, strict safe-set inclusion and invariance of a nonconstant trajectory.

## References

* S. Kolathaya and A. D. Ames, *Input-to-State Safety With Control Barrier Functions*,
  IEEE Control Systems Letters 3(1) (2019), 108–113, Definition 4, Theorem 1 and Remark 4 of
  arXiv:1803.03035v3, https://doi.org/10.1109/LCSYS.2018.2853698.
* A. D. Ames, X. Xu, J. W. Grizzle and P. Tabuada,
  *Control Barrier Function Based Quadratic Programs
  for Safety Critical Systems*, IEEE Transactions on Automatic Control 62(8) (2017), 3861–3876,
  https://doi.org/10.1109/TAC.2016.2638961.
-/

open Set
open scoped Topology

namespace MathlibExtTest.Physics.ZeroingCBFRobustness

private noncomputable def α : ℝ ≃o ℝ := OrderIso.mulLeft₀ 2 (by norm_num)

private noncomputable def drift : ℝ →L[ℝ] ℝ := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private theorem disturbance_sup :
    sSup (range fun _ : ℝ ↦ ‖(-1 : ℝ)‖) = 1 := by
  simp

private theorem certificate :
    (∀ r s : ℝ, 2 * s = r ↔ s = r / 2) ∧
    (∀ r ∈ Ici (0 : ℝ), 0 ≤ r / 2) ∧
    (0 : ℝ) / 2 = 0 ∧
    Filter.Tendsto (fun r : ℝ ↦ r / 2) (𝓝[Ici 0] 0) (𝓝 0) ∧
    {x : ℝ | 0 ≤ x} ⊆ {x : ℝ | 0 ≤ x + 1 / 2} ∧
    (∀ (I : Set ℝ), OrdConnected I → 0 ∈ I → ∀ q : ℝ → ℝ,
      IsIntegralCurveOn q (fun _ x ↦ -2 * x - 1) I →
      q 0 ∈ {x : ℝ | 0 ≤ x + 1 / 2} →
      MapsTo q (I ∩ Ici 0) {x : ℝ | 0 ≤ x + 1 / 2}) ∧
    (∀ lam : ℝ, 0 < lam → (∀ r : ℝ, 2 * r = lam * r) →
      (∀ r : ℝ, r / 2 = r / lam) ∧
      {x : ℝ | 0 ≤ x + 1 / 2} = {x : ℝ | 0 ≤ x + 1 / lam}) := by
  have result := MathlibExt.Physics.zeroing_cbf_input_to_state_safety
    (D := univ) isOpen_univ drift (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ 0)
    drift.lipschitzWith.locallyLipschitz.locallyLipschitzOn
    (LocallyLipschitz.const _).locallyLipschitzOn
    (LocallyLipschitz.const _).locallyLipschitzOn id contDiff_id.contDiffOn
    α (by simp [α]) id continuous_id.continuousOn (strictMono_id.strictMonoOn _) rfl
    1 (by norm_num) (fun x _ μ _ ↦ by
      simp only [α, OrderIso.mulLeft₀_apply, id_eq, fderiv_id,
        ContinuousLinearMap.id_apply, drift, smul_apply, smul_eq_mul, add_zero]
      have hm : -‖μ‖ ≤ μ := by simpa only [Real.norm_eq_abs] using neg_abs_le μ
      linarith)
    (fun _ ↦ (-1 : ℝ)) (by intro t; norm_num)
  have hγ (r : ℝ) : -α.symm (-r) = r / 2 := by
    change -(2⁻¹ * -r) = r / 2
    ring
  dsimp only at result
  simp only [id_eq, hγ, disturbance_sup] at result
  simp only [α, OrderIso.mulLeft₀_apply, mul_neg, neg_neg, mem_univ, true_and,
    drift, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, zero_add] at result
  refine ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1,
    result.2.2.2.2.1, ?_, result.2.2.2.2.2.2⟩
  intro I hI hI₀ q hq h₀
  exact result.2.2.2.2.2.1 I hI hI₀ q (by simpa only [sub_eq_add_neg] using hq)
    (mapsTo_univ _ _) h₀

example (r s : ℝ) : 2 * s = r ↔ s = r / 2 := certificate.1 r s

example : (∀ r ∈ Ici (0 : ℝ), 0 ≤ r / 2) ∧ (0 : ℝ) / 2 = 0 ∧
    Filter.Tendsto (fun r : ℝ ↦ r / 2) (𝓝[Ici 0] 0) (𝓝 0) :=
  ⟨certificate.2.1, certificate.2.2.1, certificate.2.2.2.1⟩

example : {x : ℝ | 0 ≤ x} ⊆ {x : ℝ | 0 ≤ x + 1 / 2} ∧
    (-1 / 4 : ℝ) ∈ {x : ℝ | 0 ≤ x + 1 / 2} ∧
    (-1 / 4 : ℝ) ∉ {x : ℝ | 0 ≤ x} := by
  exact ⟨certificate.2.2.2.2.1, by norm_num, by norm_num⟩

example : (0 : ℝ) < 1 / 2 ∧
    (∀ r : ℝ, r / 2 = r / (2 : ℝ)) ∧
    {x : ℝ | 0 ≤ x + 1 / 2} = {x : ℝ | 0 ≤ x + 1 / (2 : ℝ)} := by
  exact ⟨by norm_num, certificate.2.2.2.2.2.2 2 (by norm_num) (fun _ ↦ rfl)⟩

private noncomputable def trajectory (t : ℝ) : ℝ := -1 / 2 + Real.exp (-2 * t) / 4

private theorem trajectory_curve :
    IsIntegralCurveOn trajectory (fun _ x ↦ -2 * x - 1) (Ici 0) := by
  intro t _
  have he := ((hasDerivAt_id t).const_mul (-2)).exp
  have hq : HasDerivAt trajectory (-2 * trajectory t - 1) t := by
    convert (he.div_const 4).const_add (-1 / 2) using 1
    · rfl
    · dsimp [trajectory]
      ring
  exact hq.hasDerivWithinAt

example : MapsTo trajectory (Ici 0) {x : ℝ | 0 ≤ x + 1 / 2} ∧
    trajectory 0 = -1 / 4 ∧ trajectory 1 ≠ trajectory 0 := by
  have hinv := certificate.2.2.2.2.2.1 (Ici 0) ordConnected_Ici (by simp)
    trajectory trajectory_curve (by norm_num [trajectory, Real.exp_zero])
  refine ⟨by simpa using hinv, by norm_num [trajectory, Real.exp_zero], ?_⟩
  have he : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  simp only [trajectory, mul_zero, Real.exp_zero, mul_one]
  linarith

end MathlibExtTest.Physics.ZeroingCBFRobustness
