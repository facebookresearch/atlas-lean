/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.LocallyIntegerPolynomialCircuitCoeffDen

/-!
# Gluing along a common nonnegative tail

The two patches contain the same nonnegative tail, but one adds `-3` and the other adds `-2`.
Neither has finite complement. Gluing gives one interpolant for a sample meeting both patches.
-/

open MetaMathlibExt Polynomial

private def patch (z : ℤ) : Set ℤ := insert z (Set.Ici 0)

-- Use the positive absolute step to enter the common tail, even when the original step is negative.
private theorem commonTail (a b : ℤ) (hab : a ≠ b) :
    (patch (-3) ∩ patch (-2) ∩ {w | ∃ m : ℤ, w = a + (b - a) * m}).Infinite := by
  let d := b - a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hpos : 0 < |d| := abs_pos.mpr hd
  let point (n : ℕ) : ℤ := a + |d| * (a.natAbs + (n : ℤ))
  have hinj : Function.Injective point := by
    intro i j h
    change a + |d| * _ = a + |d| * _ at h
    exact_mod_cast add_left_cancel (mul_left_cancel₀ hpos.ne' (add_left_cancel h))
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  have hnonneg : 0 ≤ point n := by
    dsimp only [point]
    have hbase : -a ≤ (a.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs a
    nlinarith [mul_nonneg (show 0 ≤ |d| - 1 by omega)
      (show (0 : ℤ) ≤ a.natAbs + (n : ℤ) by positivity)]
  refine ⟨⟨Or.inr hnonneg, Or.inr hnonneg⟩, ?_⟩
  rcases lt_or_gt_of_ne hd with h | h
  · refine ⟨-(a.natAbs + (n : ℤ)), ?_⟩
    change a + |d| * _ = a + d * _
    rw [abs_of_neg h, neg_mul, mul_neg]
  · exact ⟨a.natAbs + (n : ℤ), by simp [point, abs_of_pos h, d]⟩

example (f : ℤ → ℤ) (h₁ : (patch (-3)).domRestrict f ∈ lipSubring (patch (-3)))
    (h₂ : (patch (-2)).domRestrict f ∈ lipSubring (patch (-2))) :
    ∃ p : ℤ[X], p.eval (-3) = f (-3) ∧ p.eval (-2) = f (-2) := by
  let U := patch (-3) ∪ patch (-2)
  suffices glued : U.domRestrict f ∈ lipSubring U by
    let a : U := ⟨-3, Or.inl (Set.mem_insert _ _)⟩
    let b : U := ⟨-2, Or.inr (Set.mem_insert _ _)⟩
    obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp glued {a, b}
    exact ⟨p, hp a (by simp), hp b (by simp)⟩
  exact lip_union_of_infinite_progression_intersections f h₁ h₂
    (fun a _ b _ hab ↦ commonTail a b hab)
