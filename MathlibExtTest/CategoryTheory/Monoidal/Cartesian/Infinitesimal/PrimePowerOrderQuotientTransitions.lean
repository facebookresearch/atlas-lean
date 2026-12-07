/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderQuotientTransitions

/-!
The order ideals `0`, `1`, and `5` in `ZMod 64` have thresholds `6`, `3`, and `1`.
The class of `-6` times the last generator survives modulo four. The inclusion
of `-3` times the intermediate generator instead gives the class of `-12`
times the last generator, which is nonzero in the larger quotient and killed
by reduction.
-/

namespace CategoryTheory.higherInfinitesimals.PrimePowerOrderQuotientTransitionsTests

noncomputable section

private abbrev big := PrimePowerOrderQuotient 2 6 0 5
private abbrev small := PrimePowerOrderQuotient 2 6 1 5
private abbrev mid := PrimePowerOrderQuotient 2 6 0 1

private theorem two_prime : Nat.Prime 2 := Nat.prime_two

private abbrev readBig : big ≃+ ZMod 32 :=
  (primePowerOrderQuotientEquiv (n := 6) two_prime (show 0 ≤ 5 by decide)).symm
private abbrev readSmall : small ≃+ ZMod 4 :=
  (primePowerOrderQuotientEquiv (n := 6) two_prime (show 1 ≤ 5 by decide)).symm
private abbrev readMid : mid ≃+ ZMod 8 :=
  (primePowerOrderQuotientEquiv (n := 6) two_prime (show 0 ≤ 1 by decide)).symm

private abbrev transition : big →+ small :=
  primePowerOrderQuotientTransition (show 0 ≤ 1 by decide)
private abbrev inclusion : mid →+ big :=
  primePowerOrderQuotientInclusion (show 1 ≤ 5 by decide)

private def bigClass (z : ℤ) : big :=
  QuotientAddGroup.mk' (primePowerOrderSubgroup 2 6 0 5) (z • primePowerOrderGenerator 2 6 5)
private def midClass (z : ℤ) : mid :=
  QuotientAddGroup.mk' (primePowerOrderSubgroup 2 6 0 1) (z • primePowerOrderGenerator 2 6 1)

private theorem read_bigClass (z : ℤ) : readBig (bigClass z) = (z : ZMod 32) := by
  unfold bigClass
  rw [← primePowerOrderQuotientEquiv_intCast two_prime (show 0 ≤ 5 by decide)]
  exact AddEquiv.symm_apply_apply _ _

private theorem read_midClass (z : ℤ) : readMid (midClass z) = (z : ZMod 8) := by
  unfold midClass
  rw [← primePowerOrderQuotientEquiv_intCast two_prime (show 0 ≤ 1 by decide)]
  exact AddEquiv.symm_apply_apply _ _

private theorem read_native_transition (z : ℤ) : readSmall (transition (bigClass z)) =
    (z : ZMod 4) := by
  change readSmall (QuotientAddGroup.mk' (primePowerOrderSubgroup 2 6 1 5)
    (z • primePowerOrderGenerator 2 6 5)) = _
  rw [← primePowerOrderQuotientEquiv_intCast two_prime (show 1 ≤ 5 by decide)]
  exact AddEquiv.symm_apply_apply _ _

private theorem native_inclusion_negative : inclusion (midClass (-3)) = bigClass (-12) := by
  let A : AddSubgroup (ZMod 64) := (primePowerOrderIdeal 2 6 1).toAddSubgroup
  let B : AddSubgroup (ZMod 64) := (primePowerOrderIdeal 2 6 5).toAddSubgroup
  let f : A →+ B := AddSubgroup.inclusion (primePowerOrderIdeal_mono 2 6 (show 1 ≤ 5 by decide))
  change QuotientAddGroup.mk' (primePowerOrderSubgroup 2 6 0 5)
    (f ((-3 : ℤ) • primePowerOrderGenerator 2 6 1)) = bigClass (-12)
  unfold bigClass
  apply congrArg (QuotientAddGroup.mk' (primePowerOrderSubgroup 2 6 0 5))
  apply Subtype.ext
  change (-3 : ℤ) • ((2 : ZMod 64) ^ (3 : ℕ)) = (-12 : ℤ) • ((2 : ZMod 64) ^ (1 : ℕ))
  decide

example : readBig (bigClass (-6)) = 26 ∧ readSmall (transition (bigClass (-6))) = 2 := by
  rw [read_bigClass, read_native_transition]
  decide

example : readMid (midClass (-3)) = 5 ∧ readBig (inclusion (midClass (-3))) = 20 := by
  rw [native_inclusion_negative, read_midClass, read_bigClass]
  decide

example : bigClass (-6) ≠ inclusion (midClass (-3)) := by
  intro h
  have hv := congrArg readBig h
  rw [native_inclusion_negative, read_bigClass, read_bigClass] at hv
  exact (by decide : (-6 : ZMod 32) ≠ (-12 : ZMod 32)) hv

example : inclusion (midClass (-3)) ∈ transition.ker ∧ bigClass (-6) ∉ transition.ker := by
  constructor
  · rw [AddMonoidHom.mem_ker, native_inclusion_negative]
    apply readSmall.injective
    rw [read_native_transition, map_zero]
    decide
  · rw [AddMonoidHom.mem_ker]
    intro h
    have hv := congrArg readSmall h
    rw [read_native_transition, map_zero] at hv
    exact (by decide : (-6 : ZMod 4) ≠ 0) hv

example : Nat.card mid = 8 :=
  card_primePowerOrderQuotient two_prime (show 0 ≤ 1 by decide)

example : ZMod.castHom (show 4 ∣ 32 by decide) (ZMod 4) (-6 : ZMod 32) = 2 := by
  change ZMod.castHom (show 4 ∣ 32 by decide) (ZMod 4) ((-6 : ℤ) : ZMod 32) = 2
  rw [map_intCast]
  decide

example : primePowerOrderResidueInclusion (p := 2) (n := 6)
    (show 0 ≤ 1 by decide) (show 1 ≤ 5 by decide) (-3 : ZMod 8) = 20 := by
  change primePowerOrderResidueInclusion (p := 2) (n := 6)
    (show 0 ≤ 1 by decide) (show 1 ≤ 5 by decide) ((-3 : ℤ) : ZMod 8) = 20
  rw [primePowerOrderResidueInclusion, ZMod.lift_coe]
  change (2 : ZMod 32) ^ (2 : ℕ) * (-3 : ZMod 32) = 20
  decide

example : primePowerOrderQuotientTransition (p := 2) (n := 6) (m := 5) (le_refl 0)
    (bigClass (-6)) = bigClass (-6) := rfl

example : primePowerOrderQuotientInclusion (p := 2) (n := 6) (k := 0) (le_refl 5)
    (bigClass (-6)) = bigClass (-6) := rfl

example : primePowerOrderQuotientTransition (p := 2) (n := 6) (m := 5)
    (show 0 ≤ 5 by decide) (bigClass (-6)) = 0 := by
  change QuotientAddGroup.mk' (primePowerOrderSubgroup 2 6 5 5)
    ((-6 : ℤ) • primePowerOrderGenerator 2 6 5) = 0
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (((-6 : ℤ) • primePowerOrderGenerator 2 6 5).property)

#print axioms primePowerOrderQuotientTransition_equiv
#print axioms primePowerOrderQuotientInclusion_equiv
#print axioms primePowerOrderQuotientInclusion_injective
#print axioms primePowerOrderQuotientTransition_ker

end
end CategoryTheory.higherInfinitesimals.PrimePowerOrderQuotientTransitionsTests
