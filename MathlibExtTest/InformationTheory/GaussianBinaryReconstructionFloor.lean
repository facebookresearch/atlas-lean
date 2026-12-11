/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianBinaryReconstructionFloor
import MathlibExt.Probability.Martingale.BipowerVariation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open InformationTheory MeasureTheory ProbabilityTheory Set

private noncomputable abbrev μ : Measure ℝ := gaussianReal 0 1

private noncomputable def loss (q : ℝ → ℝ) :=
  ∫ x, q x * (x - 1) ^ 2 + (1 - q x) * (x + 1) ^ 2 ∂μ

-- Always taking the *opposite* sign increases rather than decreases
-- the unit-amplitude risk by twice the Gaussian absolute first moment.
example :
    loss (fun x => if 0 ≤ x then 0 else 1) = 2 + 2 * Real.sqrt (2 / Real.pi) := by
  let q := fun x : ℝ => if 0 ≤ x then (0 : ℝ) else 1
  have hm : Measurable q :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  have hq (x : ℝ) : q x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : 0 ≤ x <;> simp [q, h]
  have h := (gaussian_binary_reconstruction_floor.2.2.2 q hm hq).1
  have he (x : ℝ) : (if 0 ≤ x then 1 - q x else q x) = 1 := by
    by_cases hx : 0 ≤ x <;> simp [q, hx]
  change loss q = _
  change loss q = 2 - 2 * Real.sqrt (2 / Real.pi) +
    4 * (∫ x, |x| * (if 0 ≤ x then 1 - q x else q x) ∂μ) at h
  simp only [he, mul_one] at h
  rw [MathlibExt.Probability.Martingale.integral_abs_gaussianReal] at h
  linarith

-- No randomized competitor with the same disagreement probability can beat
-- the deterministic rule that reverses the sign on [-1,1].
example (q : ℝ → ℝ) (hm : Measurable q) (hq : ∀ x, q x ∈ Icc (0 : ℝ) 1)
    (he : (∫ x, (if 0 ≤ x then 1 - q x else q x) ∂μ) =
      μ.real {x : ℝ | |x| ≤ 1}) :
    let s := fun x : ℝ => if 0 ≤ x then (1 : ℝ) else 0
    loss (fun x => if |x| ≤ 1 then 1 - s x else s x) ≤ loss q := by
  intro s
  let b := fun x : ℝ => if |x| ≤ 1 then 1 - s x else s x
  let P := fun u : ℝ → ℝ => ∫ x, (if 0 ≤ x then 1 - u x else u x) ∂μ
  have hb : P b = μ.real {x : ℝ | |x| ≤ 1} :=
    gaussian_binary_reconstruction_floor.2.2.1 1
  have h : loss b + 4 * (1 : ℝ) * (P q - P b) ≤ loss q :=
    (gaussian_binary_reconstruction_floor.2.2.2 q hm hq).2.2 1 zero_le_one
  have hsame : P q = P b := he.trans hb.symm
  simpa only [hsame, sub_self, mul_zero, add_zero] using h
