/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderQuotient

/-! The class of `2` distinguishes the strict level in modulus sixteen. -/

open CategoryTheory.higherInfinitesimals

noncomputable section

namespace PrimePowerOrderQuotientTest

private abbrev A := ZMod 16
private abbrev J (k : ℕ) := primePowerOrderIdeal 2 4 k
private abbrev Q (k l : ℕ) := PrimePowerOrderQuotient 2 4 k l
private abbrev q (k l : ℕ) : J l →+ Q k l :=
  QuotientAddGroup.mk' (primePowerOrderSubgroup 2 4 k l)

private def two : J 3 := ⟨2, Ideal.mem_span_singleton.mpr ⟨1, by decide⟩⟩
private def four : J 2 := ⟨4, Ideal.mem_span_singleton.mpr ⟨1, by decide⟩⟩
private def fourLarge : J 3 := ⟨4, Ideal.mem_span_singleton.mpr ⟨2, by decide⟩⟩

-- The native class of two is nonzero; that of four is zero in the same quotient.
example : q 2 3 two ≠ 0 ∧ q 2 3 fourLarge = 0 := by
  constructor
  · intro h
    have hz : two ∈ primePowerOrderSubgroup 2 4 2 3 :=
      (QuotientAddGroup.eq_zero_iff two).mp h
    change (2 : A) ∈ J 2 at hz
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hz
    let e := ZMod.finEquiv 16
    have excluded : ∀ j : Fin 16, (2 : A) ≠ 4 * e j := by decide
    have hb' : (2 : A) = 4 * e (e.symm b) := by
      rw [e.apply_symm_apply]
      exact hb
    exact excluded _ hb'
  · apply (QuotientAddGroup.eq_zero_iff fourLarge).mpr
    exact four.property

-- Doubling the class of two gives the class of four by the native quotient map.
example : q 2 3 two + q 2 3 two = 0 := by
  rw [← map_add]
  apply (QuotientAddGroup.eq_zero_iff (two + two)).mpr
  change (2 : A) + 2 ∈ J 2
  exact four.property

-- The repeated level kills every point, as its two ideal generators are literally equal.
example (x : Q 1 2) : x = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (primePowerOrderSubgroup 2 4 1 2) x
  apply (QuotientAddGroup.eq_zero_iff y).mpr
  change y.val ∈ J 1
  change y.val ∈ Ideal.span ({4} : Set A)
  exact y.property

example : primePowerOrderQuotientEquiv (n := 4) Nat.prime_two (show 2 ≤ 3 by decide)
    (1 : ℤ) = q 2 3 two := by
  rw [primePowerOrderQuotientEquiv_intCast, one_zsmul]
  rfl

example : primePowerOrderQuotientEquiv (n := 4) Nat.prime_two (show 1 ≤ 2 by decide)
    (1 : ℤ) = q 1 2 four := by
  rw [primePowerOrderQuotientEquiv_intCast, one_zsmul]
  rfl

private abbrev signedComparison : ZMod 8 ≃+ Q 0 3 :=
  primePowerOrderQuotientEquiv (n := 4) Nat.prime_two (show 0 ≤ 3 by decide)

private def minusTwo : J 3 := ⟨-2, Ideal.mem_span_singleton.mpr ⟨-1, by decide⟩⟩

-- The signed representatives differ in the strict native quotient.
example : q 0 3 minusTwo ≠ q 0 3 two ∧ (-1 : ZMod 8) ≠ 1 := by
  refine ⟨?_, by decide⟩
  intro h
  change ((minusTwo : J 3) : Q 0 3) = ((two : J 3) : Q 0 3) at h
  have hm := QuotientAddGroup.eq_iff_sub_mem.mp h
  change (-2 : A) - 2 ∈ J 0 at hm
  have hbot : J 0 = ⊥ := by
    change Ideal.span ({(0 : A)} : Set A) = ⊥
    simp
  rw [hbot, Ideal.mem_bot] at hm
  exact (by decide : (-2 : A) - 2 ≠ 0) hm

-- Read the actual forward map through the native cyclic equivalence.
example : signedComparison (-1 : ZMod 8) = q 0 3 minusTwo := by
  have hg : signedComparison (1 : ZMod 8) = q 0 3 two := by
    unfold signedComparison primePowerOrderQuotientEquiv
    exact zmodAddEquivOfGenerator_apply_one _ _
  have hs : -two = minusTwo := Subtype.ext (by decide : -(2 : A) = -2)
  rw [map_neg, hg, ← map_neg, hs]

-- Read the inverse on a separately supplied negative residue class.
example : signedComparison.symm (q 0 3 minusTwo) = (-1 : ZMod 8) := by
  have hs : (-1 : ℤ) • primePowerOrderGenerator 2 4 3 = minusTwo := by
    apply Subtype.ext
    change (-1 : ℤ) • (2 : A) = -2
    decide
  rw [← hs, map_zsmul]
  unfold signedComparison primePowerOrderQuotientEquiv
  exact zmodAddEquivOfGenerator_symm_apply_zsmul _ _ (-1)

end PrimePowerOrderQuotientTest
