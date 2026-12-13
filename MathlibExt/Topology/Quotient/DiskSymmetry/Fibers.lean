/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.DiskSymmetry.Models
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Rotation, mirror and generic fibers of the disk projection
-/

public noncomputable section
open Set Metric Function Complex
open scoped ComplexConjugate
namespace Topology.DiskSymmetry
local notation "D" => closedBall (0 : ℂ) 1
local notation "H" => {x : D // 0 ≤ Complex.im (Subtype.val x)}

private def turnPoints {n : ℕ} {ζ : ℂ} (hu : ‖ζ‖ = 1) (x : D) (i : Fin n) : D :=
  let u : sphere (0 : ℂ) 1 := ⟨ζ, mem_sphere_zero_iff_norm.mpr hu⟩
  (u ^ i.val) • x

private lemma preimage_rot {n : ℕ} (hn : n ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (x : D) :
    (spinning n) ⁻¹' {spinning n x} = range (turnPoints (n := n) (hζ.norm'_eq_one hn) x) := by
  ext w; change spinning n w = spinning n x ↔ _
  rw [eq_comm, Subtype.ext_iff]; change angular n x.val = angular n w.val ↔ _
  rw [angular_fiber hn hζ]; constructor
  · rintro ⟨j, hj, eq⟩; exact ⟨⟨j, hj⟩, Subtype.ext eq.symm⟩
  · rintro ⟨j, rfl⟩; exact ⟨j.val, j.isLt, rfl⟩

lemma rotation_count {n : ℕ} (hn : n ≠ 0) (x : D) :
    ((spinning n) ⁻¹' {spinning n x}).ncard = if x.val = 0 then 1 else n := by
  let ζ := exp (2 * Real.pi * I / n)
  have hζ : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp n hn
  rw [preimage_rot hn hζ]; by_cases h : x.val = 0
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have e : turnPoints (n := n) (hζ.norm'_eq_one hn) x = fun _ => x := by
      funext i; apply Subtype.ext; change ζ ^ i.val * x.val = x.val; simp [h]
    simp [e, h]
  · rw [ite_eq_right h, ncard_range_of_injective]; · simp
    intro i j e; exact Fin.ext (hζ.injOn_pow_mul h (Finset.mem_range.mpr i.isLt)
      (Finset.mem_range.mpr j.isLt) (congrArg Subtype.val e))

/-- **Dihedral disk fibers have one, $n$ or $2n$ points.**
Let $n\ge1$. Under angular multiplication followed by absolute value of the imaginary coordinate,
the fiber through zero has one point. For a nonzero input it has $n$ points if its angular image
is real and $2n$ points otherwise. The counts include the unit boundary circle.

Source: Derived here for the planar symmetries posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.9(1–3), printed p. 121. -/
theorem dihedral_count {n : ℕ} (hn : n ≠ 0) (x : D) :
    ((folding.comp (spinning n)) ⁻¹' {folding (spinning n x)}).ncard =
      if x.val = 0 then 1 else if (angular n x.val).im = 0 then n else 2 * n := by
  let z : D := ⟨conj x.val, by simpa [mem_closedBall_zero_iff] using
                              (mem_closedBall_zero_iff.mp x.property)⟩
  let F := fun v : D => (spinning n) ⁻¹' {spinning n v}
  have e : (folding.comp (spinning n)) ⁻¹' {folding (spinning n x)} = F x ∪ F z := by
    ext y; change folding (spinning n y) = folding (spinning n x) ↔ _
    rw [eq_comm, Subtype.ext_iff, Subtype.ext_iff]
    change fold (angular n x.val) = fold (angular n y.val) ↔ _
    rw [fold_eq, ← angular_conj]
    change _ ↔ spinning n y = spinning n x ∨ spinning n y = spinning n z
    simp only [Subtype.ext_iff]; rfl
  rw [e]; by_cases real : (angular n x.val).im = 0
  · have hh : spinning n z = spinning n x := Subtype.ext
      ((angular_conj n x.val).trans (conj_eq_iff_im.mpr real))
    have eq : F z = F x := by simp [F, hh]
    rw [eq, union_self]; simpa [real] using rotation_count hn x
  · have hx : x.val ≠ 0 := fun h => real (by simp [angular, h])
    have hz : z.val ≠ 0 := fun h => hx ((map_eq_zero (starRingEnd ℂ)).mp h)
    have dis : Disjoint (F x) (F z) := by
      apply disjoint_left.mpr; intro y h k
      have eq : spinning n z = spinning n x := k.symm.trans h
      apply real; apply conj_eq_iff_im.mp; rw [← angular_conj]; exact congrArg Subtype.val eq
    have fin (v : D) : (F v).Finite := by
      rw [show F v = _ from preimage_rot hn (isPrimitiveRoot_exp n hn) v]; exact finite_range _
    rw [ncard_union_eq dis (fin _) (fin _), ite_eq_right hx, ite_eq_right real]
    change ((spinning n) ⁻¹' _).ncard + ((spinning n) ⁻¹' _).ncard = _
    rw [rotation_count hn x, rotation_count hn z, ite_eq_right hx, ite_eq_right hz]; omega

end Topology.DiskSymmetry
