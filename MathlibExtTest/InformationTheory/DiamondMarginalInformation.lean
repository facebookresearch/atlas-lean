/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DiamondMarginalInformation
import Mathlib.Tactic

open Real InformationTheory MeasureTheory

-- The entropy deficit of the triangular marginal against a flat density on
-- the same interval equals log 2 − 1/2 nats (it is not the coordinate information).
example : let m := fun x : ℝ => ∫ _y in (-(1-|x|))..(1-|x|), (1/2:ℝ)
    (∫ x in (-1:ℝ)..1, m x * log 2 + negMulLog (m x) * (-1)) = log 2 - 1/2 := by
  intro m
  have shape (x : ℝ) : m x = 1-|x| := by simp [m]; ring
  have hc : Continuous m := by simp_rw [show m = fun x => 1-|x| from funext shape]; fun_prop
  have hm : (∫ x in (-1:ℝ)..1, m x) = 1 := diamond_marginal_information.2.1
  have he : (∫ x in (-1:ℝ)..1, negMulLog (m x)) = 1/2 := diamond_marginal_information.2.2.1
  have c₁ : Continuous (fun x => m x * log 2) := hc.mul_const _
  have c₂ : Continuous (fun x => negMulLog (m x) * (-1)) := (continuous_negMulLog.comp hc).mul_const _
  rw [intervalIntegral.integral_add (c₁.intervalIntegrable ..) (c₂.intervalIntegrable ..),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,hm,he]; ring
