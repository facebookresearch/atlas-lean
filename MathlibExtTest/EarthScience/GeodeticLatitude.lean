/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.EarthScience.GeodeticLatitude

/-!
# Tests for geodetic latitude on an ellipsoid of revolution

On the oblate ellipsoid with semiaxes `a = 5`, `b = 3`, exercised at the northern point
`(3, 0, 12 / 5)`, the southern point `(3, 0, -12 / 5)`, the equatorial point `(3, 4, 0)`,
and both poles, plus the north pole of the sphere `a = b = 3`. Together these cover every
conjunct of `EarthScience.geodetic_latitude_spec`: the normal is nonzero, its length is
positive, the normalized vertical component lies in `[-1, 1]`, the latitude equals the
arcsine of that component, lies in `[-π / 2, π / 2]`, takes the sign of `z`, vanishes on
the equator, and equals `±π / 2` at the poles.
-/

@[expose] public section

namespace MathlibExtTest.EarthScience.GeodeticLatitude

theorem test_normal_ne_zero :
    ((3 : ℝ) / 5 ^ 2, (0 : ℝ) / 5 ^ 2, (12 / 5 : ℝ) / 3 ^ 2) ≠ (0, 0, 0) := by
  have h := EarthScience.geodetic_latitude_spec 5 3 3 0 (12 / 5) (by norm_num)
    (by norm_num) (by norm_num)
  exact h.1

theorem test_rho_pos :
    0 < Real.sqrt (((3 : ℝ) / 5 ^ 2) ^ 2 + ((0 : ℝ) / 5 ^ 2) ^ 2 +
      ((12 / 5 : ℝ) / 3 ^ 2) ^ 2) := by
  have h := EarthScience.geodetic_latitude_spec 5 3 3 0 (12 / 5) (by norm_num)
    (by norm_num) (by norm_num)
  exact h.2.1

theorem test_abs_le_rho :
    |(12 / 5 : ℝ) / 3 ^ 2| ≤ Real.sqrt (((3 : ℝ) / 5 ^ 2) ^ 2 +
      ((0 : ℝ) / 5 ^ 2) ^ 2 + ((12 / 5 : ℝ) / 3 ^ 2) ^ 2) := by
  have h := EarthScience.geodetic_latitude_spec 5 3 3 0 (12 / 5) (by norm_num)
    (by norm_num) (by norm_num)
  exact h.2.2.1

theorem test_mem_Icc :
    ((12 / 5 : ℝ) / 3 ^ 2) / Real.sqrt (((3 : ℝ) / 5 ^ 2) ^ 2 +
      ((0 : ℝ) / 5 ^ 2) ^ 2 + ((12 / 5 : ℝ) / 3 ^ 2) ^ 2) ∈
      Set.Icc (-1) 1 := by
  have h := EarthScience.geodetic_latitude_spec 5 3 3 0 (12 / 5) (by norm_num)
    (by norm_num) (by norm_num)
  exact h.2.2.2.1

theorem test_lat_eq_arcsin :
    EarthScience.geodetic_latitude 5 3 3 0 (12 / 5) = Real.arcsin (
      ((12 / 5 : ℝ) / 3 ^ 2) / Real.sqrt (((3 : ℝ) / 5 ^ 2) ^ 2 +
        ((0 : ℝ) / 5 ^ 2) ^ 2 + ((12 / 5 : ℝ) / 3 ^ 2) ^ 2)) := by
  have h := EarthScience.geodetic_latitude_spec 5 3 3 0 (12 / 5) (by norm_num)
    (by norm_num) (by norm_num)
  exact h.2.2.2.2.1

theorem test_lat_mem_Icc :
    EarthScience.geodetic_latitude 5 3 3 0 (12 / 5) ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have h := EarthScience.geodetic_latitude_spec 5 3 3 0 (12 / 5) (by norm_num)
    (by norm_num) (by norm_num)
  exact h.2.2.2.2.2.1

theorem test_north_pos :
    0 < EarthScience.geodetic_latitude 5 3 3 0 (12 / 5) := by
  have h := EarthScience.geodetic_latitude_spec 5 3 3 0 (12 / 5) (by norm_num)
    (by norm_num) (by norm_num)
  exact h.2.2.2.2.2.2.1 (by norm_num)

theorem test_south_neg :
    EarthScience.geodetic_latitude 5 3 3 0 (-12 / 5) < 0 := by
  have h := EarthScience.geodetic_latitude_spec 5 3 3 0 (-12 / 5) (by norm_num)
    (by norm_num) (by norm_num)
  exact h.2.2.2.2.2.2.2.1 (by norm_num)

theorem test_equator :
    EarthScience.geodetic_latitude 5 3 3 4 0 = 0 := by
  have h := EarthScience.geodetic_latitude_spec 5 3 3 4 0 (by norm_num)
    (by norm_num) (by norm_num)
  exact h.2.2.2.2.2.2.2.2.1 rfl

theorem test_north_pole :
    EarthScience.geodetic_latitude 5 3 0 0 3 = Real.pi / 2 := by
  have h := EarthScience.geodetic_latitude_spec 5 3 0 0 3 (by norm_num)
    (by norm_num) (by norm_num)
  exact h.2.2.2.2.2.2.2.2.2.1

theorem test_south_pole :
    EarthScience.geodetic_latitude 5 3 0 0 (-3) = -(Real.pi / 2) := by
  have h := EarthScience.geodetic_latitude_spec 5 3 0 0 (-3) (by norm_num)
    (by norm_num) (by norm_num)
  exact h.2.2.2.2.2.2.2.2.2.2

theorem test_sphere_pole :
    EarthScience.geodetic_latitude 3 3 0 0 3 = Real.pi / 2 := by
  have h := EarthScience.geodetic_latitude_spec 3 3 0 0 3 (by norm_num)
    (by norm_num) (by norm_num)
  exact h.2.2.2.2.2.2.2.2.2.1

end MathlibExtTest.EarthScience.GeodeticLatitude
