/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Spherical.SidelnikovLocalization
import Mathlib.Tactic.NormNum

open MathlibExt.Geometry.SphericalCodeHierarchy

-- The diagonal identity also simplifies at the singular cutoff s = 1.
example (s : ℝ) : sliceCost s s = 0 := by simp
example : sliceCost 1 1 = 0 := by simp

example (r : ℕ) : localizedRate .hierarchy 0 ≤ localizedRate (.level r) 0 :=
  localizedRate_hierarchy_le_level r le_rfl zero_lt_one

-- The left endpoint can improve strictly on the original objective: the cost from 0 to 1/2
-- is exactly half a bit, whereas the unlocalized objective at 1/2 is two bits.
example : localize (fun t ↦ 4 * t) (1 / 2) < 2 := by
  have h := localize_le_slice (L := fun t ↦ 4 * t) (s := 1 / 2) (t := 0) (m := 0)
    (by constructor <;> norm_num) (by norm_num)
    (fun t ht ↦ mul_nonneg (by norm_num) ht.1)
  norm_num [sliceCost, Real.logb_self_eq_one (b := 2) (by norm_num)] at h
  linarith

-- Only the right endpoint can attain this minimum: all lower cutoffs have strictly positive
-- objective. In particular, keeping only the left endpoint gives the wrong answer.
example : localize (fun t ↦ 1 / 2 - t) (1 / 2) = 0 := by
  have h (t : ℝ) (ht : t ∈ Set.Icc 0 (1 / 2 : ℝ)) : 0 ≤ 1 / 2 - t := sub_nonneg.mpr ht.2
  apply le_antisymm
  · simpa using localize_le_self (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h
  · exact le_localize (by norm_num) (by norm_num) h

-- At cutoff zero the classical threshold is zero and the endpoint entropy is zero.
example : localizedRate .classical 0 = 0 := by simp [localizedRate, sphericalEntropy]

-- The strict row cutoff `1/2` admits `(a,b)=(2,1)`: its spectral value is `8/(5√6)`.
-- The zero-valued inner row coordinate allowed by some other objectives is not used here.
example : 3 * Real.logb 2 3 - 4 ∈ rowObjectives (1 / 2) := by
  refine ⟨2, 1, by norm_num, by norm_num, ?_, ?_⟩
  · have h₀ : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
    have h₁ : Real.sqrt 6 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) + 2 + 1 = 4 by norm_num,
      show (1 : ℝ) + 2 * 2 = 5 by norm_num, show (2 : ℝ) * (1 + 2) = 6 by norm_num, one_mul]
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith
  · norm_num [sphericalEntropy, Real.logb_self_eq_one]
    ring

-- A negative outer cutoff has no admissible slices.
example (L : ℝ → ℝ) : localize L (-1) = 0 := by
  simp [localize]
