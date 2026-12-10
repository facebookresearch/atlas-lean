/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.UnitIntervalMajorization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Tests for majorization of non-decreasing functions on the unit interval

With `∫_x^1 s ds = (1 - x²)/2` and `∫_x^1 c ds = (1 - x) c`:

* the constant `1/2` lies in `MPS(id)`: `(1 - x)/2 ≤ (1 - x²)/2` on `[0, 1]`, with equality of the
  integrals over `[0, 1]`;
* the constant `0` lies in `MPS_w(id)` but not in `MPS(id)`, whose integral over `[0, 1]` it
  misses;
* `id` lies in `MPC(id)`, and the constant `1/2` does not: `id ≺ 1/2` fails at `x = 1/2`, where
  `∫_{1/2}^1 s ds = 3/8 > 1/4`.
-/

namespace MathlibExtTest.Analysis.Convex.UnitIntervalMajorization

open MathlibExt.Analysis.Convex.UnitIntervalMajorization Set

theorem isNondecreasingRightContinuous_id : IsNondecreasingRightContinuous id :=
  ⟨monotone_id.monotoneOn _, fun _ _ => continuous_id.continuousAt.continuousWithinAt⟩

theorem isNondecreasingRightContinuous_const (c : ℝ) :
    IsNondecreasingRightContinuous fun _ => c :=
  ⟨monotone_const.monotoneOn _, fun _ _ => continuous_const.continuousAt.continuousWithinAt⟩

theorem integral_id_to_one (x : ℝ) : ∫ s in x..1, id s = (1 - x ^ 2) / 2 := by
  simp [integral_id]

theorem integral_const_to_one (x c : ℝ) : ∫ _ in x..1, c = (1 - x) * c := by
  simp

-- The constant `1/2` lies in `MPS(id)`.
example : (fun _ => (1 / 2 : ℝ)) ∈ meanPreservingSpreads id := by
  refine ⟨isNondecreasingRightContinuous_id, isNondecreasingRightContinuous_const _,
    fun x hx => ?_, ?_⟩
  · rw [integral_id_to_one, integral_const_to_one]
    nlinarith [hx.1, hx.2]
  · rw [integral_id_to_one, integral_const_to_one]
    norm_num

-- The constant `0` lies in `MPS_w(id)`.
example : (fun _ => (0 : ℝ)) ∈ weakMeanPreservingSpreads id := by
  refine ⟨⟨isNondecreasingRightContinuous_id, isNondecreasingRightContinuous_const _,
    fun x hx => ?_⟩, fun _ _ => le_rfl⟩
  rw [integral_id_to_one, integral_const_to_one]
  nlinarith [hx.1, hx.2]

-- It does not lie in `MPS(id)`: its integral over `[0, 1]` is `0`, not `1/2`.
example : (fun _ => (0 : ℝ)) ∉ meanPreservingSpreads id := by
  rintro ⟨-, -, -, h⟩
  rw [integral_id_to_one, integral_const_to_one] at h
  norm_num at h

-- `id` lies in `MPC(id)`.
example : id ∈ meanPreservingContractions id :=
  ⟨majorizes_refl isNondecreasingRightContinuous_id, fun _ hx => ⟨hx.1, hx.2⟩⟩

-- The constant `1/2` does not lie in `MPC(id)`: `id ≺ 1/2` fails at `x = 1/2`.
example : (fun _ => (1 / 2 : ℝ)) ∉ meanPreservingContractions id := by
  rintro ⟨⟨-, -, h, -⟩, -⟩
  have h' := h (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [integral_id_to_one, integral_const_to_one] at h'
  norm_num at h'

end MathlibExtTest.Analysis.Convex.UnitIntervalMajorization
