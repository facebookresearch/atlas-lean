/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.MeasureTheory.Measure.RadonProduct.Fubini
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count

/-!
# Dirac and globally infinite counting witnesses for the Borel Radon product

Counting measure on ℕ is finite on compact sets, but has infinite total mass.
A real kernel supported only at (0,1), with value -3, checks the actual Radon
product's coordinate integrals, reverse-order formula and zero-factor behavior.
All compact support and integrability facts are proved; none is a test premise.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
open scoped CompactlySupported ENNReal

namespace RadonProductDiracSmoke

private instance countNatFiniteOnCompacts :
    IsFiniteMeasureOnCompacts (Measure.count : Measure ℕ) where
  lt_top_of_isCompact := by
    intro K hK
    have hfin : K.Finite := hK.finite_of_discrete
    rw [Measure.count_apply_finite K hfin]
    simp

private def spike (n : ℕ) (c : ℝ) : C_c(ℕ, ℝ) where
  toFun x := if x = n then c else 0
  continuous_toFun := continuous_of_discreteTopology
  hasCompactSupport' := by
    refine HasCompactSupport.intro (isCompact_singleton : IsCompact ({n} : Set ℕ)) ?_
    intro x hx
    exact if_neg (by simpa only [mem_singleton_iff] using hx)

private theorem integral_count_spike (n : ℕ) (c : ℝ) :
    (∫ x : ℕ, (if x = n then c else 0) ∂Measure.count) = c := by
  have hi := (spike n c).integrable (μ := (Measure.count : Measure ℕ))
  calc
    (∫ x : ℕ, (if x = n then c else 0) ∂Measure.count) =
        ∑' x : ℕ, (Measure.count : Measure ℕ).real {x} • spike n c x :=
      integral_countable hi
    _ = c := by simp [Measure.real, spike]

private def negativeKernel : C_c(ℕ × ℕ, ℝ) where
  toFun p := if p.1 = 0 then (if p.2 = 1 then -3 else 0) else 0
  continuous_toFun := continuous_of_discreteTopology
  hasCompactSupport' := by
    refine HasCompactSupport.intro
      (isCompact_singleton : IsCompact ({(0, 1)} : Set (ℕ × ℕ))) ?_
    intro p hp
    have hne : p ≠ (0, 1) := by simpa only [mem_singleton_iff] using hp
    by_cases hx : p.1 = 0
    · have hy : p.2 ≠ 1 := fun hy => hne (Prod.ext hx hy)
      simp only [hx, if_pos, hy, if_false]
    · simp only [hx, if_false]

private theorem inner_count_negativeKernel (x : ℕ) :
    (∫ y : ℕ, negativeKernel (x, y) ∂Measure.count) =
      if x = 0 then -3 else 0 := by
  by_cases hx : x = 0
  · subst x
    have hfun : (fun y : ℕ => negativeKernel (0, y)) =
        (fun y : ℕ => if y = 1 then (-3 : ℝ) else 0) := by
      funext y
      rfl
    change (∫ y : ℕ, negativeKernel (0, y) ∂Measure.count) = (-3 : ℝ)
    exact (congrArg (fun f : ℕ → ℝ => ∫ y : ℕ, f y ∂Measure.count) hfun).trans
      (integral_count_spike 1 (-3))
  · have hfun : (fun y : ℕ => negativeKernel (x, y)) = (fun _ : ℕ => (0 : ℝ)) := by
      funext y
      change (if x = 0 then (if y = 1 then (-3 : ℝ) else 0) else 0) = 0
      exact ite_eq_right hx
    have hz : (∫ y : ℕ, (0 : ℝ) ∂Measure.count) = 0 := by simp
    have hint : (∫ y : ℕ, negativeKernel (x, y) ∂Measure.count) = 0 :=
      (congrArg (fun f : ℕ → ℝ => ∫ y : ℕ, f y ∂Measure.count) hfun).trans hz
    simpa only [hx, ite_false] using hint

/-- This is not a globally finite-measure test disguised as a Radon witness. -/
example : (Measure.count : Measure ℕ) univ = ∞ :=
  Measure.count_apply_infinite Set.infinite_univ

/-- The actual coordinate-integral constructor returns the signed row value. -/
example : CompactlySupportedContinuousMap.integralRight
    (Measure.count : Measure ℕ) negativeKernel 0 = -3 := by
  rw [CompactlySupportedContinuousMap.integralRight_apply]
  simpa using inner_count_negativeKernel 0

/-- Away from the compact support, the coordinate integral is zero. -/
example : CompactlySupportedContinuousMap.integralRight
    (Measure.count : Measure ℕ) negativeKernel 1 = 0 := by
  rw [CompactlySupportedContinuousMap.integralRight_apply]
  simpa using inner_count_negativeKernel 1

-- The production constructor is a measure on the Borel topological product.
local instance natProductBorelMeasurableSpace : MeasurableSpace (ℕ × ℕ) :=
  borel (ℕ × ℕ)
local instance natProductBorelSpace : BorelSpace (ℕ × ℕ) := ⟨rfl⟩

/-- Dirac factors recover the actual kernel value at arbitrary coordinates. -/
example (a b : ℕ) :
    (∫ z : ℕ × ℕ, negativeKernel z
      ∂Measure.radonProd (Measure.dirac a) (Measure.dirac b)) =
      negativeKernel (a, b) := by
  rw [Measure.integral_radonProd]
  simp only [integral_dirac]

/-- The Radon product of two globally infinite counting measures sees the signed spike. -/
example :
    (∫ z : ℕ × ℕ, negativeKernel z
      ∂Measure.radonProd (Measure.count : Measure ℕ) (Measure.count : Measure ℕ)) = -3 := by
  rw [Measure.integral_radonProd]
  simp_rw [inner_count_negativeKernel]
  exact integral_count_spike 0 (-3)

/-- Mixed factors select the nonzero row, using the defining forward formula. -/
example :
    (∫ z : ℕ × ℕ, negativeKernel z
      ∂Measure.radonProd (Measure.dirac 0) (Measure.count : Measure ℕ)) = -3 := by
  rw [Measure.integral_radonProd]
  simp only [integral_dirac]
  simpa using inner_count_negativeKernel 0

/-- Reversing the integration order keeps the same value for the asymmetric kernel. -/
example :
    (∫ z : ℕ × ℕ, negativeKernel z
      ∂Measure.radonProd (Measure.dirac 0) (Measure.count : Measure ℕ)) = -3 := by
  rw [Measure.integral_radonProd_swap]
  simp only [integral_dirac]
  simpa using inner_count_negativeKernel 0

/-- Swapping factors without transposing the kernel selects a different, zero column. -/
example :
    (∫ z : ℕ × ℕ, negativeKernel z
      ∂Measure.radonProd (Measure.count : Measure ℕ) (Measure.dirac 0)) = 0 := by
  rw [Measure.integral_radonProd]
  simp [negativeKernel]

/-- A zero first factor contributes no mass, even when the second has infinite total mass. -/
example :
    (∫ z : ℕ × ℕ, negativeKernel z
      ∂Measure.radonProd (0 : Measure ℕ) (Measure.count : Measure ℕ)) = 0 := by
  rw [Measure.integral_radonProd]
  simp

/-- The same zero boundary holds in the second coordinate. -/
example :
    (∫ z : ℕ × ℕ, negativeKernel z
      ∂Measure.radonProd (Measure.count : Measure ℕ) (0 : Measure ℕ)) = 0 := by
  rw [Measure.integral_radonProd]
  simp

end RadonProductDiracSmoke
