/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.Fourier.ZTransform

/-! Tests for ROC radii and disjointness, shifts, initial values, and convolution. -/

open MathlibExt.Analysis.Fourier.ZTransform
open MathlibExt.Analysis.FunctionalAnalysis.IntConvolution (intConv)
open scoped BigOperators

set_option warningAsError true

-- The negative point on the boundary is excluded too, not just the pole at `1`.
example : (-1 : ℂ) ∉ roc (geomRight 1) := by
  simp [mem_roc_geomRight_iff]

example : (-1 : ℂ) ∉ roc (geomLeft 1) := by
  simp [mem_roc_geomLeft_iff (by norm_num : (1 : ℂ) ≠ 0)]

example : (0 : ℂ) ∉ roc (geomLeft 1) := by
  simp [mem_roc_geomLeft_iff (by norm_num : (1 : ℂ) ≠ 0)]

example : Disjoint (roc (geomRight 2)) (roc (geomLeft 2)) :=
  roc_geomRight_disjoint_geomLeft (by norm_num)

private theorem unit_geom_roc : (2 : ℂ) ∈ roc (geomRight 1) := by
  apply mem_roc_geomRight_iff.mpr
  rw [norm_one, Complex.norm_two]
  norm_num

-- The right-sided unit geometric sequence admits radius `2` but not the boundary radius `1`.
example : (2 : ℝ) ∈ rocRadii (geomRight 1) := by
  rw [← ofReal_mem_roc_iff (r := 2) (by norm_num)]
  have h : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [h]
  exact unit_geom_roc

example : (1 : ℝ) ∉ rocRadii (geomRight 1) := by
  rw [← ofReal_mem_roc_iff (r := 1) (by norm_num)]
  have h : ((1 : ℝ) : ℂ) = 1 := by norm_num
  rw [h]
  simp [mem_roc_geomRight_iff]

example : zTransform (geomRight 1) 2 = 2 := by
  rw [zTransform_geomRight unit_geom_roc]
  norm_num

-- At `z = 1`, the signed left series with parameter `2` sums to `-1`.
example : zTransform (geomLeft 2) 1 = -1 := by
  have ha : (2 : ℂ) ≠ 0 := by norm_num
  have hr : (1 : ℂ) ∈ roc (geomLeft 2) := by
    apply (mem_roc_geomLeft_iff ha).mpr
    rw [norm_one, Complex.norm_two]
    norm_num
  rw [zTransform_geomLeft ha hr]
  norm_num

private def earlyImpulse (n : ℤ) : ℂ := if n = -1 then 3 else 0

private theorem earlyImpulse_roc : (2 : ℂ) ∈ roc earlyImpulse := by
  refine ⟨by norm_num, ?_⟩
  exact (hasSum_single (f := fun n : ℤ => ‖zTerm earlyImpulse 2 n‖) (-1)
    (fun n hn => by simp [zTerm, earlyImpulse, hn])).summable

private theorem earlyImpulse_transform : zTransform earlyImpulse 2 = 6 := by
  rw [zTransform, tsum_eq_single (-1)]
  · norm_num [zTerm, earlyImpulse]
  · intro n hn
    simp [zTerm, earlyImpulse, hn]

-- A delay moves the impulse from `-1` to `1` and changes the exponent from `1` to `-1`.
example : zTransform (ControlTheory.shiftₗ ℂ ℂ 2 earlyImpulse) 2 = 3 / 2 := by
  rw [zTransform_shift earlyImpulse_roc, earlyImpulse_transform]
  norm_num [zpow_neg, zpow_natCast]

example : zTransform (ControlTheory.shiftₗ ℂ ℂ (-1) earlyImpulse) 2 = 12 := by
  rw [zTransform_shift earlyImpulse_roc, earlyImpulse_transform]
  norm_num

example : (2 : ℂ) ∈ roc (ControlTheory.shiftₗ ℂ ℂ (-1) earlyImpulse) := by
  rw [roc_shift]
  exact earlyImpulse_roc

private def twoTap (n : ℕ) : ℂ := if n = 0 then 3 else if n = 1 then 4 else 0

private theorem twoTap_zero_off (n : ℕ) (hn : n ∉ ({0, 1} : Finset ℕ)) : twoTap n = 0 := by
  have h0 : n ≠ 0 := fun he => hn (by simp [he])
  have h1 : n ≠ 1 := fun he => hn (by simp [he])
  simp [twoTap, h0, h1]

private theorem twoTap_roc : (2 : ℂ) ∈ oneSidedRoc twoTap := by
  refine mem_oneSidedRoc_iff.mpr ⟨by norm_num, ?_⟩
  refine summable_of_hasFiniteSupport (({0, 1} : Finset ℕ).finite_toSet.subset ?_)
  intro n hs
  by_contra hn
  exact hs (by simp [twoTap_zero_off n hn])

private theorem twoTap_transform : zTransformOneSided twoTap 2 = 5 := by
  rw [zTransformOneSided_eq_tsum twoTap_roc, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · norm_num [twoTap, Finset.sum_pair, zpow_neg, zpow_natCast]
  · intro n hn
    simp [twoTap_zero_off n hn]

-- With `x 0 = 3`, the initial-value subtraction gives `2 * (5 - 3)`, not `2 * 5`.
example : zTransformOneSided (fun n => twoTap (n + 1)) 2 = 4 := by
  rw [zTransformOneSided_advance twoTap_roc, twoTap_transform]
  norm_num [twoTap]

-- The native bilateral convolution of two non-summable unweighted inputs has an ROC at `2`.
example : (2 : ℂ) ∈ roc (intConv (geomRight 1) (geomRight 1)) :=
  mem_roc_intConv unit_geom_roc unit_geom_roc

example : Summable (fun k : ℤ => ‖geomRight 1 k * geomRight 1 (2 - k)‖) :=
  summable_norm_intConv_term unit_geom_roc unit_geom_roc 2

example : zTransform (intConv (geomRight 1) (geomRight 1)) 2 = 4 := by
  rw [zTransform_intConv unit_geom_roc unit_geom_roc, zTransform_geomRight unit_geom_roc]
  norm_num

example : zTransform (intConv earlyImpulse (geomRight 1)) 2 = 12 := by
  rw [zTransform_intConv earlyImpulse_roc unit_geom_roc, earlyImpulse_transform,
    zTransform_geomRight unit_geom_roc]
  norm_num

-- Both terms of the finite causal sum at index `1` contribute to native convolution.
example : intConv (ControlTheory.zeroExt ℂ ℂ twoTap) (ControlTheory.zeroExt ℂ ℂ twoTap) 1 = 24 := by
  change intConv (ControlTheory.zeroExt ℂ ℂ twoTap) (ControlTheory.zeroExt ℂ ℂ twoTap)
    ((1 : ℕ) : ℤ) = 24
  rw [intConv_zeroExt_nat]
  unfold ControlTheory.causalConv
  rw [AdditiveCombinatorics.sumConv_apply]
  have hr : Finset.range (1 + 1) = ({0, 1} : Finset ℕ) := by decide
  rw [hr]
  norm_num [twoTap, Finset.sum_pair]

example : zTransformOneSided (ControlTheory.causalConv twoTap twoTap) 2 = 25 := by
  rw [zTransformOneSided_causalConv twoTap_roc twoTap_roc, twoTap_transform]
  norm_num
