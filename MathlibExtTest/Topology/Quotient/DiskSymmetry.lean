/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Quotient.DiskSymmetry.Axis
import MathlibExt.Topology.Quotient.DiskSymmetry.Cover
import Mathlib.Tactic

/-!
# Disk orbit and transverse-axis clients
-/

noncomputable section
open Set Metric Complex Topology.DiskSymmetry
open scoped ComplexConjugate
namespace DiskSymmetryTest
local notation "D" => closedBall (0 : ℂ) 1
local notation "B" => closedBall (0 : WithLp 2 (ℝ × ℂ)) 1
local notation "H" => {x : D // 0 ≤ Complex.im (Subtype.val x)}

example : Nonempty (Quot (fun x y : D => y.val = -x.val) ≃ₜ D) := disk_models.1
example : Nonempty (Quot (fun x y : D => y.val = conj x.val) ≃ₜ D) := disk_models.2.1
example : Nonempty (Quot (fun x y : D => y.val = Complex.I * x.val) ≃ₜ D) := disk_models.2.2
example (x : D) : ‖(rotationDisk (by decide) isPrimitiveRoot_I (Quot.mk _ x)).val‖ = ‖x.val‖ := by
  rw [rotation_read, norm_angular]
example (n : ℕ) (hn : 0 < n) : Quot (fun x y : D =>
    y.val = exp (2 * Real.pi * Complex.I / n) * x.val ∨ y.val = conj x.val) ≃ₜ D :=
  (dihedralHalf hn.ne' (isPrimitiveRoot_exp n hn.ne')).trans roundHalf
example : IsCoveringMapOn (spinning 4) {x : D | x.val ≠ 0} := punctured_cover (by decide)
example : ¬ IsCoveringMap (spinning 4) := not_cover (by decide)
example (x : D) : spinning 1 x = x := Subtype.ext (angular_one x.val)
example (x : D) : (reflectionDisk (Quot.mk _ x)) = roundHalf (folding x) := reflection_read x
example (x : D) : (folding x).val.val.im = |x.val.im| := by rfl

private def origin : D := ⟨0, by norm_num⟩
private def rimI : D := ⟨Complex.I, by norm_num⟩
example : ((spinning 4) ⁻¹' {spinning 4 rimI}).ncard = 4 := by
  rw [rotation_count (by decide)]; simp [rimI]
example : ((folding.comp (spinning 4)) ⁻¹' {folding (spinning 4 origin)}).ncard = 1 := by
  rw [dihedral_count (by decide)]; simp [origin]
example : ((folding.comp (spinning 4)) ⁻¹' {folding (spinning 4 rimI)}).ncard = 4 := by
  rw [dihedral_count (by decide)]; simp [rimI, angular, NormedSpace.normalize, Complex.I_pow_four]
example : ((folding.comp (spinning 1)) ⁻¹' {folding (spinning 1 rimI)}).ncard = 2 := by
  rw [dihedral_count (by decide)]; norm_num [rimI, angular_one]

example (p : B) : (cyclicBall (by decide) isPrimitiveRoot_I (Quot.mk _ p)).val.fst = p.val.fst := by
  rw [cyclic_read]; rfl
example : Quot (fun x y : B => x.val.fst = y.val.fst ∧
    ((∃ j < 4, y.val.snd = Complex.I ^ j * x.val.snd) ∨
      (∃ j < 4, y.val.snd = Complex.I ^ j * conj x.val.snd))) ≃ₜ B :=
  (transverseHalf (by decide) isPrimitiveRoot_I).trans transverseRound
example (p : B) (h : p.val.snd = 0) :
    Nat.card {q : B // (q.val.fst, angular 4 q.val.snd) =
        (p.val.fst, angular 4 p.val.snd)} = 1 := by
  simpa [h] using (axis_counts (n := 4) (by decide) p).1
example (x : D) (hx : x.val ≠ 0) : IsEvenlyCovered (spinning 3) x ((spinning 3) ⁻¹' {x}) :=
  (branch_origin (by decide) x).mpr hx
end DiskSymmetryTest
