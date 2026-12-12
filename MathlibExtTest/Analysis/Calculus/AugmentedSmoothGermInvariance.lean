/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.AugmentedSmoothGermInvariance
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
The actual first jet at the origin identifies two globally distinct functions which agree on
the open unit ball. Their shared value in the dual numbers is `1 + ε`.
-/

noncomputable section

open ContDiffTaylor Filter
open scoped ContDiff Topology

namespace AugmentedSmoothGermInvarianceTest

private theorem smoothDifferentiableAt (f : smoothFunctions ℝ) : DifferentiableAt ℝ f.val 0 :=
  (show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp) 0

private def firstJet : smoothFunctions ℝ →ₐ[ℝ] DualNumber ℝ where
  toFun f := ⟨f.val 0, deriv f.val 0⟩
  map_one' := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact deriv_const _ _
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · rfl
    · change deriv (f.val * g.val) 0 = f.val 0 * deriv g.val 0 + deriv f.val 0 * g.val 0
      rw [deriv_mul (smoothDifferentiableAt f) (smoothDifferentiableAt g), add_comm]
  map_zero' := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact deriv_const _ _
  map_add' f g := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact deriv_add (smoothDifferentiableAt f) (smoothDifferentiableAt g)
  commutes' r := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact deriv_const _ _

private def augmentation : DualNumber ℝ →ₐ[ℝ] ℝ := TrivSqZeroExt.fstHom ℝ ℝ ℝ

private theorem firstJet_reduction (f : smoothFunctions ℝ) :
    augmentation (firstJet f) = f.val 0 := rfl

private theorem isUnit_of_augmentation_ne_zero (z : DualNumber ℝ) (hz : augmentation z ≠ 0) :
    IsUnit z :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hz)

private def affineFunction : smoothFunctions ℝ :=
  ⟨fun t ↦ 1 + t, by
    change ContDiff ℝ ∞ (fun t : ℝ ↦ 1 + t)
    exact contDiff_const.add contDiff_id⟩

private def shiftedBump : ContDiffBump (2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def alteredFunction : smoothFunctions ℝ :=
  affineFunction + ⟨shiftedBump, shiftedBump.contDiff⟩

private theorem agreeOnBall :
    Set.EqOn affineFunction.val alteredFunction.val (Metric.ball 0 1) := by
  intro y hy
  have hylt : y < 1 := (abs_lt.mp (by simpa [Real.dist_eq] using hy : |y| < 1)).2
  have hb : shiftedBump y = 0 := shiftedBump.zero_of_le_dist (by
    change (1 : ℝ) / 2 ≤ dist y 2
    rw [Real.dist_eq, abs_of_neg (by linarith : y - 2 < 0)]
    linarith)
  change 1 + y = 1 + y + shiftedBump y
  rw [hb, add_zero]

private theorem globallyDistinct : affineFunction ≠ alteredFunction := by
  intro heq
  have heval := congrArg (fun f : smoothFunctions ℝ ↦ f.val 2) heq
  have hb : shiftedBump 2 = 1 := shiftedBump.eventuallyEq_one.eq_of_nhds
  change (1 : ℝ) + 2 = 1 + 2 + shiftedBump 2 at heval
  rw [hb] at heval
  norm_num at heval

private theorem firstJet_affine : firstJet affineFunction = 1 + DualNumber.eps := by
  apply TrivSqZeroExt.ext
  · change (1 : ℝ) + 0 = 1 + 0
    rfl
  · change deriv (fun t : ℝ ↦ 1 + t) 0 = 0 + 1
    rw [zero_add]
    exact ((hasDerivAt_id (0 : ℝ)).const_add 1).deriv

/-- A nonzero first jet, including its infinitesimal coefficient, is unchanged by adding a
nonzero smooth bump supported outside the open unit ball. -/
example : Set.EqOn affineFunction.val alteredFunction.val (Metric.ball 0 1) ∧
    affineFunction ≠ alteredFunction ∧ firstJet alteredFunction = 1 + DualNumber.eps ∧
    (firstJet alteredFunction).snd = 1 := by
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ zero_lt_one
  have hagree : affineFunction.val =ᶠ[𝓝 (0 : ℝ)] alteredFunction.val :=
    Filter.mem_of_superset hball agreeOnBall
  have hjet := algHom_eq_of_eventuallyEq augmentation
    (fun z hz ↦ isUnit_of_augmentation_ne_zero z (hz.trans_ne one_ne_zero))
    firstJet firstJet_reduction hagree
  have hliteral := hjet.symm.trans firstJet_affine
  exact ⟨agreeOnBall, globallyDistinct, hliteral,
    (congrArg TrivSqZeroExt.snd hliteral).trans (zero_add 1)⟩

end AugmentedSmoothGermInvarianceTest
