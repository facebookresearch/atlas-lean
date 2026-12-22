/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.SchoenbergCriticalPoints

open Polynomial

namespace SchoenbergCriticalPointsTest

-- Centering removes the mean term. The hypothesis and the conclusion still count roots
-- with their algebraic multiplicities; no splitting or root-enumeration input is needed.
example (p : ℂ[X]) (hd : 3 ≤ p.natDegree) (h : p.roots.sum = 0) :
    (p.derivative.roots.map (fun w ↦ ‖w‖ ^ 2)).sum ≤
      ((p.natDegree : ℝ) - 2) / p.natDegree * (p.roots.map (fun z ↦ ‖z‖ ^ 2)).sum := by
  simpa only [h, zero_div, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using
    p.schoenberg_critical_point_bound hd

-- The nonmonic translated cubic 5(X-2)^3 attains equality: its three roots contribute 12,
-- its two critical points contribute 8, and the mean term contributes the missing 4.
example :
    let p : ℂ[X] := C 5 * (X - C 2) ^ 3
    (p.derivative.roots.map (fun w ↦ ‖w‖ ^ 2)).sum = 8 ∧
      (p.roots.map (fun z ↦ ‖z‖ ^ 2)).sum = 12 ∧ ‖p.roots.sum / (3 : ℂ)‖ ^ 2 = 4 := by
  intro p
  have hr : p.roots = 3 • ({2} : Multiset ℂ) := by
    dsimp only [p]
    rw [roots_C_mul _ (by norm_num), roots_pow, roots_X_sub_C]
  have hder : p.derivative = C 15 * (X - C 2) ^ 2 := by
    dsimp only [p]
    simp [derivative_pow, C_ofNat]
    ring
  have hw : p.derivative.roots = 2 • ({2} : Multiset ℂ) := by
    rw [hder, roots_C_mul _ (by norm_num), roots_pow, roots_X_sub_C]
  rw [hr, hw]
  norm_num [Multiset.map_nsmul, two_nsmul, three_nsmul]

-- Four distinct, noncollinear roots of unit norm. The critical points are all zero,
-- whereas Schoenberg's right side is two: the inequality can be strict.
example :
    let p := (X : ℂ[X]) ^ 4 - 1
    (p.derivative.roots.map (fun w ↦ ‖w‖ ^ 2)).sum = 0 ∧
      (p.roots.map (fun z ↦ ‖z‖ ^ 2)).sum = 4 ∧ p.roots.sum = 0 := by
  intro p
  let z : Multiset ℂ := {1, -1, Complex.I, -Complex.I}
  have he : p = (z.map (fun a ↦ X - C a)).prod := by
    have hi : (C Complex.I : ℂ[X]) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq]; simp
    simp [z, p]
    linear_combination ((X : ℂ[X]) ^ 2 - 1) * hi
  have hr : p.roots = z := by rw [he, roots_multiset_prod_X_sub_C]
  have hder : p.derivative = C 4 * X ^ 3 := by simp [p, derivative_pow]
  have hw : p.derivative.roots = 3 • ({0} : Multiset ℂ) := by
    rw [hder, roots_C_mul _ (by norm_num), roots_pow, roots_X]
  rw [hw, hr]
  norm_num [z, Multiset.map_nsmul, three_nsmul]

end SchoenbergCriticalPointsTest
