/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteRevenueCertificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram

noncomputable section

private abbrev Types : Unit → Type := fun _ ↦ Unit
private def b₀ : (i : Unit) → Types i := fun _ ↦ ()
private def v : (i : Unit) → Types i → Unit → ℝ := fun _ _ _ ↦ -2
private def p : ((i : Unit) → Types i) → ℝ := fun _ ↦ 1

-- An outcome with value -2 requires a subsidy. The upper-bound proof needs a negative
-- multiplier on normalization, not a negative multiplier on the IR inequality.
private def certificate : UpperCertificate (ExPostUpperRow.lhs v) (revenueRow p) where
  size := 1
  row := fun _ ↦ .ir () b₀
  weight := fun _ ↦ 1
  weight_nonneg := fun _ ↦ zero_le_one
  massWeight := fun _ ↦ -2
  stationarity := by
    apply LinearMap.ext
    intro x
    simp only [revenueRow, Fintype.sum_unique, p, ExPostUpperRow.lhs, exPostIRRow,
      utilityRow_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.neg_apply,
      v, massRow, one_smul]
    have h : (default : (i : Unit) → Types i) = b₀ := Subsingleton.elim _ _
    rw [h, show (default : Unit) = () from rfl]
    ring

private def subsidized : Mechanism Types Unit := fun _ ↦ (.single (), fun _ ↦ -2)

example : exPostOPT v p = -2 := by
  have hx : ExPostFeasible v (ofMechanism subsidized) := by
    rw [exPostFeasible_ofMechanism_iff]
    refine ⟨fun _ _ _ ↦ le_rfl, ?_⟩
    intro i b
    norm_num [utility, subsidized, Taxation.quasilinearUtility, expectedValue, v]
  have hR : revenueRow p (ofMechanism subsidized) = -2 := by
    norm_num [expectedRevenue, subsidized, p, Fintype.sum_unique]
  have hc : certificate.bound ExPostUpperRow.rhs = -2 := by
    unfold UpperCertificate.bound
    change (∑ j : Fin 1, 1 * ExPostUpperRow.rhs
      (ExPostUpperRow.ir (F := Unit) () b₀)) + (∑ _ : (i : Unit) → Types i, (-2 : ℝ)) = -2
    norm_num [ExPostUpperRow.rhs, Fintype.sum_unique]
  exact (exPost_isGreatest_of_certificate certificate hx (hR.trans hc.symm)).csSup_eq.trans hR
