/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.AmariBumpBumpConditionAndProfile

/-!
# Tests for the necessary condition and bump profile

Corollaries of `Domains.Biology.Neuroscience.AmariBumpBumpConditionAndProfile.bump_condition_and_profile` on a
general bump: for a continuous stationary solution `U` with excited region `(0, a)` and
`a > 0`, evaluating the profile at the right endpoint and combining it with the necessary
condition gives the endpoint value `U a = h`, and the condition rearranges to `W(a) = h - s`.
Evaluating the profile at the left endpoint instead exercises the `W(x - a)` term, which is
`W(-a) = -W(a)` there by evenness of the kernel, and gives `U 0 = h`.

Sources: S. Amari, "Dynamics of pattern formation in lateral-inhibition type neural fields",
Biol. Cybern. 27 (1977) 77–87.
-/

namespace DomainsTest.Biology.Neuroscience.AmariBumpBumpConditionAndProfile

open WantedExt.Biology.Neuroscience.AmariBumpWanted
open Domains.Biology.Neuroscience.AmariBumpBumpConditionAndProfile

/-- **Endpoint value and rearranged condition.** For a bump of width `a > 0`, the profile at
the right endpoint combined with the necessary condition gives `U a = h`, and the condition
itself gives `W(a) = h - s`. -/
public theorem bump_endpoint_value {w : ℝ → ℝ} (hw : IsKernel w) (h s a : ℝ)
    (ha : 0 < a) (U : ℝ → ℝ) (hU : Continuous U)
    (hstat : ∀ x, U x = fieldInput w h s U x)
    (hex : {x | h < U x} = Set.Ioo 0 a) :
    U a = h ∧ kernelPrimitive w a = h - s := by
  obtain ⟨hcond, hprof⟩ := bump_condition_and_profile hw h s a ha U hU hstat hex
  have hW0 : kernelPrimitive w 0 = 0 := by simp [kernelPrimitive]
  refine ⟨?_, eq_sub_of_add_eq hcond⟩
  rw [hprof a, sub_self, hW0, sub_zero]
  exact hcond

/-- **Left endpoint value.** For a bump of width `a > 0`, the profile at the left endpoint
combined with evenness of the kernel (`W(-a) = -W(a)`) and the necessary condition gives
`U 0 = h`. -/
public theorem bump_left_endpoint_value {w : ℝ → ℝ} (hw : IsKernel w) (h s a : ℝ)
    (ha : 0 < a) (U : ℝ → ℝ) (hU : Continuous U)
    (hstat : ∀ x, U x = fieldInput w h s U x)
    (hex : {x | h < U x} = Set.Ioo 0 a) :
    U 0 = h := by
  obtain ⟨hcond, hprof⟩ := bump_condition_and_profile hw h s a ha U hU hstat hex
  have hW0 : kernelPrimitive w 0 = 0 := by simp [kernelPrimitive]
  have hWneg : kernelPrimitive w (-a) = -kernelPrimitive w a := by
    have h : (∫ x in (0 : ℝ)..(-a), w x) = ∫ x in (0 : ℝ)..(-a), w (-x) := by
      simp only [hw.even]
    unfold kernelPrimitive
    rw [h, intervalIntegral.integral_comp_neg, neg_neg, neg_zero,
      intervalIntegral.integral_symm]
  rw [hprof 0, zero_sub, hW0, hWneg, sub_neg_eq_add, zero_add]
  exact hcond

end DomainsTest.Biology.Neuroscience.AmariBumpBumpConditionAndProfile
