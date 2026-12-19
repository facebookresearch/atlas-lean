/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.SurfaceErosionRelease
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Biochemistry.SurfaceErosionRelease`

A sphere of radius `2` eroding at speed `1` is exhausted at time `2`; at time `1` it has released
`1 - (1/2)^3 = 7/8` of its drug, and from time `2` on all of it.
-/

namespace DomainsTest.Biology.Biochemistry.SurfaceErosionRelease

open Domains.Biology.Biochemistry.SurfaceErosionRelease

/-- The remaining volume of a sphere of radius `2` eroding at speed `1`. -/
private noncomputable def sphereVolume (t : ℝ) : ℝ := 4 / 3 * Real.pi * max (2 - 1 * t) 0 ^ 3

example : 1 - sphereVolume 1 / sphereVolume 0 = 7 / 8 := by
  have h := ((surfaceErosion_release (a := 2) (C₀ := 1) (v := 1) (n := 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) sphereVolume (by norm_num) (by norm_num)
    (fun _ _ => rfl)).1.1 1 (by norm_num) (by norm_num))
  simp only at h
  rw [h]
  norm_num

example (t : ℝ) (ht : 2 ≤ t) : 1 - sphereVolume t / sphereVolume 0 = 1 :=
  ((surfaceErosion_release (a := 2) (C₀ := 1) (v := 1) (n := 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) sphereVolume (by norm_num) (by norm_num)
    (fun _ _ => rfl)).1.2 t (by norm_num; exact ht))

#print axioms surfaceErosion_release

end DomainsTest.Biology.Biochemistry.SurfaceErosionRelease
