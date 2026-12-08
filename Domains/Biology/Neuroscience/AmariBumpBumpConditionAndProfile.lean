/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.AmariBump
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Necessary condition and bump profile for Amari's neural-field bumps

Let `w` be continuous, even and integrable, `h, s ∈ ℝ`, `a > 0`, and let `U : ℝ → ℝ` be
continuous with `U x = fieldInput w h s U x` for every `x` and excited region
`{x | h < U x} = (0, a)`. Then `W(a) + s = h` and `U x = W(x) - W(x - a) + s` for every `x`,
where `W(a) = ∫_0^a w`. The main result is
`Domains.Biology.Neuroscience.AmariBumpBumpConditionAndProfile.bump_condition_and_profile`. The
boundary value
`U a = h` comes from the frontier of the excited region; the field input is rewritten as an
interval integral through the Heaviside indicator and a change of variables; the condition
follows by evaluating the stationary equation at `x = a`, and the profile by splitting
`∫_0^x` at `x - a`.

Sources: S. Amari, "Dynamics of pattern formation in lateral-inhibition type neural fields",
Biol. Cybern. 27 (1977) 77–87.
-/

namespace Domains.Biology.Neuroscience.AmariBumpBumpConditionAndProfile
open WantedExt.Biology.Neuroscience.AmariBumpWanted

open MeasureTheory Set

private theorem endpoint_value {U : ℝ → ℝ} {h a : ℝ} (hU : Continuous U) (ha : 0 < a)
    (hex : {x | h < U x} = Ioo 0 a) : U a = h := by
  have hboundary := frontier_lt_subset_eq (f := fun _ : ℝ ↦ h) continuous_const hU
  rw [hex, frontier_Ioo ha] at hboundary
  exact (hboundary (by simp : a ∈ ({0, a} : Set ℝ))).symm

private theorem fieldInput_eq_integral {w U : ℝ → ℝ} {h s a : ℝ} (ha : 0 < a)
    (hex : {y | h < U y} = Ioo 0 a) (x : ℝ) :
    fieldInput w h s U x = (∫ z in (x - a)..x, w z) + s := by
  classical
  have hfun : (fun y ↦ w (x - y) * heaviside (U y - h)) =
      (Ioo 0 a).indicator (fun y ↦ w (x - y)) := by
    funext y
    have hy : 0 < U y - h ↔ y ∈ Ioo 0 a := by
      rw [← hex, mem_ofPred_eq, sub_pos]
    by_cases hm : y ∈ Ioo 0 a
    · simp [heaviside, hy.mpr hm, indicator_of_mem hm]
    · simp [heaviside, mt hy.mp hm, indicator_of_notMem hm]
  rw [fieldInput, hfun, integral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_comp_sub_left, sub_zero]

/-- **Necessary condition and bump profile** (Amari 1977). Let `w` be continuous, even and
integrable, `h, s ∈ ℝ`, `a > 0`, and let `U : ℝ → ℝ` be continuous with `U x = fieldInput w h s U x`
for every `x` (a stationary solution) and excited region `{x | h < U x} = (0, a)`. Then
`W(a) + s = h` and `U x = W(x) - W(x - a) + s` for every `x`.

Source: S. Amari, "Dynamics of pattern formation in lateral-inhibition type neural fields",
Biol. Cybern. 27 (1977) 77–87. -/
public theorem bump_condition_and_profile {w : ℝ → ℝ} (hw : IsKernel w) (h s a : ℝ)
    (ha : 0 < a) (U : ℝ → ℝ) (hU : Continuous U) (hstat : ∀ x, U x = fieldInput w h s U x)
    (hex : {x | h < U x} = Set.Ioo 0 a) :
    kernelPrimitive w a + s = h ∧
      ∀ x, U x = kernelPrimitive w x - kernelPrimitive w (x - a) + s := by
  have hUa : U a = h := endpoint_value hU ha hex
  have hfa : fieldInput w h s U a = kernelPrimitive w a + s := by
    rw [fieldInput_eq_integral ha hex a, sub_self]
    simp only [kernelPrimitive]
  have hcond : kernelPrimitive w a + s = h := hfa.symm.trans ((hstat a).symm.trans hUa)
  refine ⟨hcond, fun x => ?_⟩
  have hsub : (∫ z in (x - a)..x, w z)
      = (∫ z in (0 : ℝ)..x, w z) - ∫ z in (0 : ℝ)..(x - a), w z :=
    eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hw.continuous.intervalIntegrable 0 (x - a)) (hw.continuous.intervalIntegrable (x - a) x))
  rw [hstat x, fieldInput_eq_integral ha hex x, hsub]
  simp only [kernelPrimitive]

end Domains.Biology.Neuroscience.AmariBumpBumpConditionAndProfile
