/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Electromagnetism.ImageChargeGroundedPlane

/-!
# Tests for the image charge above a grounded conducting plane

Concrete positive and negative charges test harmonicity, the field away from the axis, induced
charge, and force. The zero-charge case checks the resulting zero force.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume II, New Millennium Edition, Basic Books, 2010, Sections 6-7 and 6-8,
Eqs. (6.28)–(6.30), https://www.feynmanlectures.caltech.edu/II_06.html.
-/

open Filter Topology MeasureTheory Real

namespace MathlibExtTest.Physics.ImageChargeGroundedPlane

private def s : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 2]
private def sImage : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, -2]
private def plane (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) := !₂[u 0, u 1, 0]
private noncomputable def potential (q : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  q / (4 * π * 3) * (‖x - s‖⁻¹ - ‖x - sImage‖⁻¹)
private noncomputable def regular (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(5 / (4 * π * 3)) * ‖x - sImage‖⁻¹
private noncomputable def field (q : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -gradient (potential q) x
private noncomputable def density (q : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 * (field q (plane u)) 2
private noncomputable def forceDensity (q : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  (q * density q u / (4 * π * 3 * ‖s - plane u‖ ^ 3)) • (s - plane u)
private noncomputable def force (q : ℝ) : EuclideanSpace ℝ (Fin 3) := ∫ u, forceDensity q u
local notation "solution" =>
  MathlibExt.Physics.imageCharge_groundedPlane (a := 2) (ε₀ := 3) (by norm_num) (by norm_num)

example : InnerProductSpace.HarmonicAt (potential 5) !₂[1, 2, 3] := by
  apply (solution 5).1 !₂[1, 2, 3]
  constructor
  · norm_num
  · intro h
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    norm_num at h

example : potential 5 (plane !₂[3, 4]) = 0 := by
  exact (solution 5).2.1 !₂[3, 4]

example : Tendsto (potential 5)
    ((comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) ⊓
      𝓟 {x | 0 ≤ x 2 ∧ x ≠ s}) (𝓝 0) := by
  exact (solution 5).2.2.1

example : InnerProductSpace.HarmonicAt regular s := by
  apply (solution 5).2.2.2.1 s
  simp [s]

example : regular !₂[1, 2, 3] =
    potential 5 !₂[1, 2, 3] - 5 / (4 * π * 3 * ‖(!₂[1, 2, 3] : EuclideanSpace ℝ (Fin 3)) - s‖) := by
  apply (solution 5).2.2.2.2.1
  constructor
  · norm_num
  · intro h
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    norm_num at h

example : HasGradientAt (potential 5) (-(field 5 (plane !₂[3, 4]))) (plane !₂[3, 4]) := by
  exact ((solution 5).2.2.2.2.2.1 !₂[3, 4]).1

example : field 5 (plane !₂[3, 4]) =
    (-5 / (3 * π * (29 : ℝ) ^ (3 / 2 : ℝ))) • EuclideanSpace.single 2 1 := by
  have h : field 5 (plane !₂[3, 4]) =
      (-5 * 2 / (2 * π * 3 * ((2 : ℝ) ^ 2 + 3 ^ 2 + 4 ^ 2) ^ (3 / 2 : ℝ))) •
        EuclideanSpace.single 2 1 := ((solution 5).2.2.2.2.2.1 !₂[3, 4]).2
  norm_num only at h
  rw [h]
  congr 1
  field_simp
  norm_num

example : density 5 !₂[3, 4] = -5 / (π * (29 : ℝ) ^ (3 / 2 : ℝ)) := by
  have h : density 5 !₂[3, 4] =
      -5 * 2 / (2 * π * ((2 : ℝ) ^ 2 + 3 ^ 2 + 4 ^ 2) ^ (3 / 2 : ℝ)) :=
    (solution 5).2.2.2.2.2.2.1 !₂[3, 4]
  norm_num only at h
  rw [h]
  field_simp
  norm_num

example : Integrable (density 5) := by
  exact (solution 5).2.2.2.2.2.2.2.1

example : (∫ u, density 5 u) = -5 := by
  exact (solution 5).2.2.2.2.2.2.2.2.1

example : Integrable (forceDensity 5) := by
  exact (solution 5).2.2.2.2.2.2.2.2.2.1

example : force 5 = (5 * (-5) / (4 * π * 3 * ‖s - sImage‖ ^ 3)) • (s - sImage) := by
  exact (solution 5).2.2.2.2.2.2.2.2.2.2.1

example : force 5 = -(25 / (192 * π)) • EuclideanSpace.single 2 1 := by
  have h : force 5 = -(5 ^ 2 / (4 * π * 3 * (2 * (2 : ℝ)) ^ 2)) •
      EuclideanSpace.single 2 1 := (solution 5).2.2.2.2.2.2.2.2.2.2.2.1
  norm_num only at h
  rw [h]
  congr 1
  field_simp
  norm_num

example : ‖force 5‖ = 25 / (192 * π) := by
  have h : ‖force 5‖ = 5 ^ 2 / (4 * π * 3 * (2 * (2 : ℝ)) ^ 2) :=
    (solution 5).2.2.2.2.2.2.2.2.2.2.2.2.1
  norm_num only at h
  rw [h]
  field_simp
  norm_num

example : (force 5) 2 < 0 := by
  exact (solution 5).2.2.2.2.2.2.2.2.2.2.2.2.2 (by norm_num)

example : (∫ u, density (-5) u) = 5 := by
  have h : (∫ u, density (-5) u) = -(-5) := (solution (-5)).2.2.2.2.2.2.2.2.1
  simpa only [neg_neg] using h

example : (force (-5)) 2 < 0 := by
  exact (solution (-5)).2.2.2.2.2.2.2.2.2.2.2.2.2 (by norm_num)

example : force 0 = 0 := by
  have h : force 0 = -((0 : ℝ) ^ 2 / (4 * π * 3 * (2 * (2 : ℝ)) ^ 2)) •
      EuclideanSpace.single 2 1 := (solution 0).2.2.2.2.2.2.2.2.2.2.2.1
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, zero_smul] using h

end MathlibExtTest.Physics.ImageChargeGroundedPlane
