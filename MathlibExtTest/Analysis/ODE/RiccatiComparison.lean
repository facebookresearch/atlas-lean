/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
public import MathlibExt.Analysis.ODE.RiccatiComparison

/-!
# Tests for comparison of scalar Riccati inequalities

The functions `1 / (t + c)` solve `y' + y ^ 2 = 0`; we compare them on `(0, ∞)`.
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExtTest.Analysis.ODE.RiccatiComparison

theorem hasDerivAt_inv_add {c s : ℝ} (hs : s + c ≠ 0) :
    HasDerivAt (fun t ↦ (t + c)⁻¹) (-((s + c) ^ 2)⁻¹) s := by
  convert ((hasDerivAt_id' s).add_const c).inv hs using 1
  ring

theorem riccati_inv_add (c s : ℝ) :
    -((s + c) ^ 2)⁻¹ + (s + c)⁻¹ ^ 2 = 0 := by
  rw [inv_pow]
  ring

-- `1 / (t + 1)` lies below `1 / t`, which is singular at `0`.
example (t : ℝ) (ht : 0 < t) : (t + 1)⁻¹ ≤ (t + 0)⁻¹ := by
  refine riccati_le_of_eventually_sub_lt (a := 0) (b := t + 1) (u := fun t ↦ (t + 1)⁻¹)
    (v := fun t ↦ (t + 0)⁻¹) (u' := fun t ↦ -((t + 1) ^ 2)⁻¹) (v' := fun t ↦ -((t + 0) ^ 2)⁻¹)
    (fun s hs ↦ hasDerivAt_inv_add (by linarith [hs.1]))
    (fun s hs ↦ hasDerivAt_inv_add (by linarith [hs.1]))
    (fun s hs ↦ by
      rw [riccati_inv_add, riccati_inv_add])
    ⟨0, ?_⟩ (fun ε hε ↦ ?_) t ⟨ht, by linarith⟩
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    positivity
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have : (s + 1)⁻¹ < (s + 0)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
    linarith

-- Limit form: `1 / (t + 2) - 1 / (t + 1) → -1 / 2` at `0⁺`.
example (t : ℝ) (ht : 0 < t) : (t + 2)⁻¹ ≤ (t + 1)⁻¹ := by
  refine riccati_le_of_tendsto_sub (a := 0) (b := t + 1) (L := 2⁻¹ - 1)
    (u := fun t ↦ (t + 2)⁻¹) (v := fun t ↦ (t + 1)⁻¹) (u' := fun t ↦ -((t + 2) ^ 2)⁻¹)
    (v' := fun t ↦ -((t + 1) ^ 2)⁻¹)
    (fun s hs ↦ hasDerivAt_inv_add (by linarith [hs.1]))
    (fun s hs ↦ hasDerivAt_inv_add (by linarith [hs.1]))
    (fun s hs ↦ by
      rw [riccati_inv_add, riccati_inv_add])
    ⟨0, ?_⟩ ?_ (by norm_num) t ⟨ht, by linarith⟩
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    positivity
  · have h : ContinuousAt (fun t : ℝ ↦ (t + 2)⁻¹ - (t + 1)⁻¹) 0 := by
      fun_prop (disch := norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds

-- From a regular point: `1 / (t + 2) ≤ 1 / (t + 1)` on `[0, 1)`.
example : ∀ t ∈ Ico (0 : ℝ) 1, (t + 2)⁻¹ ≤ (t + 1)⁻¹ :=
  riccati_le_of_le_left (u' := fun t ↦ -((t + 2) ^ 2)⁻¹) (v' := fun t ↦ -((t + 1) ^ 2)⁻¹)
    (by fun_prop (disch := norm_num)) (by fun_prop (disch := norm_num))
    (fun s hs ↦ hasDerivAt_inv_add (by linarith [hs.1]))
    (fun s hs ↦ hasDerivAt_inv_add (by linarith [hs.1]))
    (fun s hs ↦ by
      rw [riccati_inv_add, riccati_inv_add])
    (by norm_num)

end MathlibExtTest.Analysis.ODE.RiccatiComparison
