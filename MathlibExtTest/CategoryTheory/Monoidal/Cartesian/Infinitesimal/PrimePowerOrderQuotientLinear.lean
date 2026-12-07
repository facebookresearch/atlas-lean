/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderQuotientLinear

/-!
# Signed scalar coordinates in a relative quotient

At modulus `3^7` and orders `1` and `3`, the cyclic modulus is `9`. A scalar `11`
sends the marked class `-1` to `-2`, and the nonzero scalar `9` kills that class.
The repeated level gives the zero quotient.
-/

noncomputable section

open CategoryTheory.higherInfinitesimals

namespace PrimePowerOrderQuotientLinearTest

private abbrev S := ZMod (3 ^ 7)
private abbrev Q := PrimePowerOrderQuotient 3 7 1 3
private abbrev J := primePowerOrderIdeal 3 7 3
private abbrev project := QuotientAddGroup.mk' (primePowerOrderSubgroup 3 7 1 3)
private abbrev gen := primePowerOrderGenerator 3 7 3
private theorem primeThree : Nat.Prime 3 := by decide
private theorem orders : 1 ≤ 3 := by decide

local instance : Module S (ZMod 9) := primePowerOrderMarkedModule 3 7 1 3

private abbrev linear := primePowerOrderQuotientLinearEquiv (n := 7) primeThree orders
private def negative : Q := project ((-1 : ℤ) • gen)

private theorem nativeScalar : (11 : S) • negative = project ((-11 : ℤ) • gen) := by
  change project ((11 : S) • ((-1 : ℤ) • gen)) = _
  apply congrArg project
  apply Subtype.ext
  change (11 : S) * ((-1 : ℤ) • ((3 : S) ^ 2)) = (-11 : ℤ) • ((3 : S) ^ 2)
  decide

private theorem markedScalar : linear.symm ((11 : S) • negative) = ((-2 : ℤ) : ZMod 9) := by
  have h : linear ((-11 : ℤ) : ZMod 9) = project ((-11 : ℤ) • gen) :=
    primePowerOrderQuotientEquiv_intCast (n := 7) primeThree orders (-11)
  rw [nativeScalar, ← h, LinearEquiv.symm_apply_apply]
  decide

example : linear.symm ((11 : S) • negative) ≠ 0 := by
  rw [markedScalar]
  decide

example : (11 : S) • (((-1 : ℤ) : ZMod 9)) = ((-2 : ℤ) : ZMod 9) := by
  change ZMod.castHom (primePowerOrderMarkedModulus_dvd 3 7 1 3) (ZMod 9) (11 : S) *
    ((-1 : ℤ) : ZMod 9) = _
  have h : ZMod.castHom (primePowerOrderMarkedModulus_dvd 3 7 1 3) (ZMod 9) (11 : S) = 11 :=
    map_natCast _ 11
  rw [h]
  decide

private theorem negative_nonzero : negative ≠ 0 := by
  have hrep : linear ((-1 : ℤ) : ZMod 9) = negative :=
    primePowerOrderQuotientEquiv_intCast (n := 7) primeThree orders (-1)
  intro h
  exact (by decide : ((-1 : ℤ) : ZMod 9) ≠ 0)
    (linear.injective (hrep.trans (h.trans (map_zero linear).symm)))

example : (9 : S) ≠ 0 ∧ negative ≠ 0 ∧ (9 : S) • negative = 0 := by
  refine ⟨by decide, negative_nonzero, ?_⟩
  change project ((9 : S) • ((-1 : ℤ) • gen)) = 0
  apply (QuotientAddGroup.eq_zero_iff _).2
  change (9 : S) * ((-1 : ℤ) • ((3 : S) ^ 2)) ∈ primePowerOrderIdeal 3 7 1
  apply Ideal.mem_span_singleton.mpr
  change (3 : S) ^ 4 ∣ (9 : S) * ((-1 : ℤ) • ((3 : S) ^ 2))
  exact ⟨-1, by decide⟩

example (q : PrimePowerOrderQuotient 3 7 1 1) : q = 0 := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (primePowerOrderSubgroup 3 7 1 1) q
  exact (QuotientAddGroup.eq_zero_iff a).2 a.property

end PrimePowerOrderQuotientLinearTest
