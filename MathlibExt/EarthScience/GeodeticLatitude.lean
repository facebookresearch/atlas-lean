/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Geodetic latitude on an ellipsoid of revolution

This module defines `EarthScience.geodetic_latitude`, the signed angle in radians of the
outward ellipsoid normal above the equatorial plane, and proves
`EarthScience.geodetic_latitude_spec`: on the reference ellipsoid with semiaxes `a ≥ b > 0`,
the outward normal is nonzero, its Euclidean length is positive, its normalized vertical
component lies in `[-1, 1]`, the latitude lies in `[-π / 2, π / 2]`, has the sign of `z`, and
equals `π / 2` and `-π / 2` at the north and south poles.

Sources: J. P. Snyder, *Map Projections: A Working Manual*, USGS Professional Paper 1395
(1987), §2, pp. 8–10, and §3, pp. 11–19, especially “Auxiliary latitudes,” p. 13,
https://pubs.usgs.gov/pp/1395/report.pdf; Penn State GEOG 160, §2.4 “The Nearly Spherical
Earth,” especially §2.4.1, https://courses.ems.psu.edu/geog160/node/1915.
-/

@[expose] public noncomputable section

namespace EarthScience

/-- Geodetic latitude in radians, computed from the outward ellipsoid normal. -/
def geodetic_latitude (a b x y z : ℝ) : ℝ :=
  Real.arcsin ((z / b ^ 2) /
    Real.sqrt (x ^ 2 / a ^ 4 + y ^ 2 / a ^ 4 + z ^ 2 / b ^ 4))

/-- On the reference ellipsoid with semiaxes `a ≥ b > 0`, geodetic latitude is the
principal inverse-sine angle of the outward normal above the equatorial plane, in radians.
The normal `(x / a², y / a², z / b²)` is nonzero, its Euclidean length is positive,
and its normalized vertical component belongs to `[-1, 1]`. Latitude belongs to
`[-π / 2, π / 2]`, has the sign of `z` (positive northward), and is `π / 2` and
`-π / 2` at the north and south poles. The case `a = b` and both poles are included.

Sources: J. P. Snyder, *Map Projections: A Working Manual*, USGS Professional Paper 1395
(1987), §2, pp. 8–10, and §3, pp. 11–19, especially “Auxiliary latitudes,” p. 13,
https://pubs.usgs.gov/pp/1395/report.pdf; Penn State GEOG 160, §2.4 “The Nearly Spherical
Earth,” especially §2.4.1, https://courses.ems.psu.edu/geog160/node/1915. -/
public theorem geodetic_latitude_spec (a b x y z : ℝ)
    (hba : b ≤ a) (hb : 0 < b)
    (hp : (x ^ 2 + y ^ 2) / a ^ 2 + z ^ 2 / b ^ 2 = 1) :
    let nx := x / a ^ 2
    let ny := y / a ^ 2
    let nz := z / b ^ 2
    let ρ := Real.sqrt (nx ^ 2 + ny ^ 2 + nz ^ 2)
    (nx, ny, nz) ≠ (0, 0, 0) ∧
    0 < ρ ∧
    |nz| ≤ ρ ∧
    nz / ρ ∈ Set.Icc (-1) 1 ∧
    geodetic_latitude a b x y z = Real.arcsin (nz / ρ) ∧
    geodetic_latitude a b x y z ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
    (0 < z → 0 < geodetic_latitude a b x y z) ∧
    (z < 0 → geodetic_latitude a b x y z < 0) ∧
    (z = 0 → geodetic_latitude a b x y z = 0) ∧
    geodetic_latitude a b 0 0 b = Real.pi / 2 ∧
    geodetic_latitude a b 0 0 (-b) = -(Real.pi / 2) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have ha2 : 0 < a ^ 2 := pow_pos ha 2
  have hb2 : 0 < b ^ 2 := pow_pos hb 2
  have ha2' : a ^ 2 ≠ 0 := ne_of_gt ha2
  have hb2' : b ^ 2 ≠ 0 := ne_of_gt hb2
  have hne : (x / a ^ 2, y / a ^ 2, z / b ^ 2) ≠ (0, 0, 0) := by
    intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, hy, hz⟩ := h
    have hx0 : x = 0 := by
      rcases div_eq_zero_iff.mp hx with h | h
      · exact h
      · exact absurd h ha2'
    have hy0 : y = 0 := by
      rcases div_eq_zero_iff.mp hy with h | h
      · exact h
      · exact absurd h ha2'
    have hz0 : z = 0 := by
      rcases div_eq_zero_iff.mp hz with h | h
      · exact h
      · exact absurd h hb2'
    rw [hx0, hy0, hz0] at hp
    norm_num at hp
  have hρ : 0 < Real.sqrt ((x / a ^ 2) ^ 2 + (y / a ^ 2) ^ 2 +
      (z / b ^ 2) ^ 2) := by
    rw [Real.sqrt_pos]
    have hnn : 0 ≤ (x / a ^ 2) ^ 2 + (y / a ^ 2) ^ 2 + (z / b ^ 2) ^ 2 := by
      positivity
    refine lt_of_le_of_ne hnn ?_
    intro hzero
    rw [eq_comm] at hzero
    have hxy : 0 ≤ (x / a ^ 2) ^ 2 + (y / a ^ 2) ^ 2 := by positivity
    have hz : 0 ≤ (z / b ^ 2) ^ 2 := sq_nonneg _
    rw [add_eq_zero_iff_of_nonneg hxy hz] at hzero
    obtain ⟨hxy0, hz0⟩ := hzero
    have hx : 0 ≤ (x / a ^ 2) ^ 2 := sq_nonneg _
    have hy : 0 ≤ (y / a ^ 2) ^ 2 := sq_nonneg _
    rw [add_eq_zero_iff_of_nonneg hx hy] at hxy0
    obtain ⟨hx0, hy0⟩ := hxy0
    rw [sq_eq_zero_iff] at hx0 hy0 hz0
    rw [hx0, hy0, hz0] at hne
    exact hne rfl
  have hle : |z / b ^ 2| ≤ Real.sqrt ((x / a ^ 2) ^ 2 + (y / a ^ 2) ^ 2 +
      (z / b ^ 2) ^ 2) := by
    have hx : 0 ≤ (x / a ^ 2) ^ 2 := sq_nonneg _
    have hy : 0 ≤ (y / a ^ 2) ^ 2 := sq_nonneg _
    have h : (z / b ^ 2) ^ 2 ≤ (x / a ^ 2) ^ 2 + (y / a ^ 2) ^ 2 +
        (z / b ^ 2) ^ 2 :=
      le_add_of_nonneg_left (add_nonneg hx hy)
    calc |z / b ^ 2| = Real.sqrt ((z / b ^ 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((x / a ^ 2) ^ 2 + (y / a ^ 2) ^ 2 + (z / b ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt h
  have hmem : (z / b ^ 2) / Real.sqrt ((x / a ^ 2) ^ 2 + (y / a ^ 2) ^ 2 +
      (z / b ^ 2) ^ 2) ∈ Set.Icc (-1) 1 := by
    rw [Set.mem_Icc]
    have habs : |(z / b ^ 2) / Real.sqrt ((x / a ^ 2) ^ 2 + (y / a ^ 2) ^ 2 +
        (z / b ^ 2) ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hρ, div_le_one hρ]
      exact hle
    exact abs_le.mp habs
  have hsqrt : Real.sqrt (x ^ 2 / a ^ 4 + y ^ 2 / a ^ 4 + z ^ 2 / b ^ 4)
      = Real.sqrt ((x / a ^ 2) ^ 2 + (y / a ^ 2) ^ 2 + (z / b ^ 2) ^ 2) := by
    congr 1
    have pa : (a ^ 2) ^ 2 = a ^ 4 := by ring
    have pb : (b ^ 2) ^ 2 = b ^ 4 := by ring
    simp only [div_pow]
    rw [pa, pb]
  have heq : geodetic_latitude a b x y z = Real.arcsin ((z / b ^ 2) /
      Real.sqrt ((x / a ^ 2) ^ 2 + (y / a ^ 2) ^ 2 + (z / b ^ 2) ^ 2)) := by
    unfold geodetic_latitude
    rw [hsqrt]
  have hIcc : geodetic_latitude a b x y z ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Icc, heq]
    exact ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have hpos : 0 < z → 0 < geodetic_latitude a b x y z := by
    intro hz
    rw [heq, Real.arcsin_pos]
    exact div_pos (div_pos hz hb2) hρ
  have hneg : z < 0 → geodetic_latitude a b x y z < 0 := by
    intro hz
    rw [heq, Real.arcsin_lt_zero]
    exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos hz hb2) hρ
  have hzero : z = 0 → geodetic_latitude a b x y z = 0 := by
    intro hz
    rw [heq, hz, zero_div, zero_div, Real.arcsin_zero]
  have ha4 : a ^ 4 ≠ 0 := pow_ne_zero 4 ha0
  have hb4 : b ^ 4 ≠ 0 := pow_ne_zero 4 hb0
  have hN : geodetic_latitude a b 0 0 b = Real.pi / 2 := by
    have h1 : (0 : ℝ) ^ 2 / a ^ 4 + 0 ^ 2 / a ^ 4 + b ^ 2 / b ^ 4 =
        (1 / b) ^ 2 := by
      field_simp
      ring
    have harg : (b / b ^ 2) / (1 / b) = 1 := by
      field_simp
    unfold geodetic_latitude
    rw [h1, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / b), harg,
      Real.arcsin_one]
  have hS : geodetic_latitude a b 0 0 (-b) = -(Real.pi / 2) := by
    have hsq : (-b : ℝ) ^ 2 = b ^ 2 := by ring
    have h1 : (0 : ℝ) ^ 2 / a ^ 4 + 0 ^ 2 / a ^ 4 + (-b) ^ 2 / b ^ 4 =
        (1 / b) ^ 2 := by
      rw [hsq]
      field_simp
      ring
    have harg : (-b / b ^ 2) / (1 / b) = -1 := by
      field_simp
    unfold geodetic_latitude
    rw [h1, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / b), harg,
      Real.arcsin_neg_one]
  exact ⟨hne, hρ, hle, hmem, heq, hIcc, hpos, hneg, hzero, hN, hS⟩

end EarthScience
