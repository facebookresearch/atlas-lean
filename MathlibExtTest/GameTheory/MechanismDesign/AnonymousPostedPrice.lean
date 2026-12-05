/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

/-! # Boundary cases for anonymous pricing

The strict refusal event excludes mass at the price. No bidder means no sale even if the
price is zero; one willing bidder suffices even in the presence of a lower bid.
-/

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

example : anonymousReceipt 4 (![4, 1] : Fin 2 → ℝ) = 4 := by
  have h : ∃ i, (4 : ℝ) ≤ (![4, 1] : Fin 2 → ℝ) i := ⟨0, by norm_num⟩
  simp [anonymousReceipt, h]

example : (Measure.pi (fun _ : Fin 1 => Measure.dirac (3 : ℝ))).real
    {v | ∃ i, 3 ≤ v i} = 1 := by
  rw [anonymousSaleProbability_eq]
  simp [measureReal_def]

-- Compute the integral directly, without invoking either product formula.
example : (∫ v, anonymousReceipt 3 v ∂Measure.pi
    (fun _ : Fin 1 => Measure.dirac (3 : ℝ))) = 3 := by
  have he : Measure.pi (fun _ : Fin 1 => Measure.dirac (3 : ℝ)) =
      Measure.dirac (fun _ : Fin 1 => (3 : ℝ)) := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.dirac_apply' _ (MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i))]
    have hmem : (fun _ : Fin 1 => (3 : ℝ)) ∈ univ.pi s ↔ 3 ∈ s 0 := by
      change (∀ i ∈ (univ : Set (Fin 1)), (3 : ℝ) ∈ s i) ↔ _
      simp [Fin.forall_fin_one]
    by_cases h : (3 : ℝ) ∈ s 0
    · have hw := hmem.mpr h
      rw [indicator_of_mem hw]
      simp [indicator_of_mem h]
    · have hw : (fun _ : Fin 1 => (3 : ℝ)) ∉ univ.pi s := fun hv => h (hmem.mp hv)
      rw [indicator_of_notMem hw]
      simp [indicator_of_notMem h]
  rw [he, integral_dirac]
  simp [anonymousReceipt]

example : (1 : ℝ) - ProbabilityTheory.cdf (Measure.dirac (3 : ℝ)) 3 = 0 := by
  simp [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]

example : (Measure.pi (fun _ : Fin 0 => Measure.dirac (0 : ℝ))).real
    {v | ∃ i, 0 ≤ v i} = 0 := by
  rw [anonymousSaleProbability_eq]
  simp

example : anonymousReceipt (-1) (fun _ : Unit => (-2 : ℝ)) >
    anonymousReceipt (-1) (fun _ : Unit => (0 : ℝ)) := by
  norm_num [anonymousReceipt]

private noncomputable def twoPoint (a b : ℝ) : Measure ℝ :=
  (2 : ENNReal)⁻¹ • (Measure.dirac a + Measure.dirac b)

private instance (a b : ℝ) : IsProbabilityMeasure (twoPoint a b) := by
  constructor
  norm_num [twoPoint, add_apply, ENNReal.inv_two_add_inv_two]

-- Three of the four equiprobable profiles accept, including the tie in the first law.
example : (∫ v, anonymousReceipt 4 v ∂Measure.pi
    (fun i : Bool => if i then twoPoint 2 5 else twoPoint 1 4)) = 3 := by
  let μ := fun i : Bool => if i then twoPoint 2 5 else twoPoint 1 4
  let inst (i : Bool) : IsProbabilityMeasure (μ i) := by cases i <;> dsimp [μ] <;> infer_instance
  change (∫ v, anonymousReceipt 4 v ∂Measure.pi μ) = 3
  rw [expectedAnonymousRevenue_eq]
  norm_num [μ, twoPoint, Measure.real, add_apply, Measure.dirac_apply' _ measurableSet_Iio,
    Set.indicator, Fintype.prod_bool]
