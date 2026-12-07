/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderQuotientModulusReduction

/-!
# Signed reduction of a relative order quotient

For orders `1` and `3`, reducing modulo `3^9` to modulo `3^7` takes the marked
class `-1` to `-3`. Reduction to modulus `3^3` instead kills this class, even
though the target relative quotient still has a nontrivial generator.
-/

noncomputable section

open CategoryTheory.higherInfinitesimals

namespace PrimePowerOrderQuotientModulusReductionTest

private theorem primeThree : Nat.Prime 3 := by decide
private theorem drop : 7 ≤ 9 := by decide
private theorem orders : 1 ≤ 3 := by decide
private abbrev source := PrimePowerOrderQuotient 3 9 1 3
private abbrev target := PrimePowerOrderQuotient 3 7 1 3
private abbrev reduce : source →+ target := primePowerOrderQuotientModulusReduction drop

private abbrev markSource := primePowerOrderQuotientEquiv (n := 9) primeThree orders
private abbrev markTarget := primePowerOrderQuotientEquiv (n := 7) primeThree orders

private def sourceRep : primePowerOrderIdeal 3 9 3 :=
  (-1 : ℤ) • primePowerOrderGenerator 3 9 3

private def targetRep : primePowerOrderIdeal 3 7 3 :=
  (-3 : ℤ) • primePowerOrderGenerator 3 7 3

private theorem readRep :
    reduce (QuotientAddGroup.mk' (primePowerOrderSubgroup 3 9 1 3) sourceRep) =
      QuotientAddGroup.mk' (primePowerOrderSubgroup 3 7 1 3) targetRep := by
  unfold reduce primePowerOrderQuotientModulusReduction
  rw [QuotientAddGroup.map_mk']
  apply congrArg (QuotientAddGroup.mk' (primePowerOrderSubgroup 3 7 1 3))
  apply Subtype.ext
  change ZMod.castHom (Nat.pow_dvd_pow 3 drop) (ZMod (3 ^ 7))
      ((-1 : ℤ) • ((3 : ZMod (3 ^ 9)) ^ 3)) = (-3 : ℤ) • ((3 : ZMod (3 ^ 7)) ^ 2)
  have hc : ZMod.castHom (Nat.pow_dvd_pow 3 drop) (ZMod (3 ^ 7)) (3 : ZMod (3 ^ 9)) = 3 :=
    map_natCast _ 3
  rw [map_zsmul, map_pow, hc]
  decide

private def signedSource : source := markSource ((-1 : ℤ) : ZMod 9)
private def signedTarget : target := markTarget ((-3 : ℤ) : ZMod 9)

private theorem signedSource_rep : signedSource =
    QuotientAddGroup.mk' (primePowerOrderSubgroup 3 9 1 3) sourceRep :=
  primePowerOrderQuotientEquiv_intCast (n := 9) primeThree orders (-1)

private theorem signedTarget_rep : signedTarget =
    QuotientAddGroup.mk' (primePowerOrderSubgroup 3 7 1 3) targetRep :=
  primePowerOrderQuotientEquiv_intCast (n := 7) primeThree orders (-3)

example : reduce signedSource = signedTarget :=
  (congrArg reduce signedSource_rep).trans (readRep.trans signedTarget_rep.symm)

example : signedTarget ≠ 0 ∧ signedTarget ≠ markTarget 3 := by
  refine ⟨?_, fun h ↦ (by decide : ((-3 : ℤ) : ZMod 9) ≠ 3) (markTarget.injective h)⟩
  intro h
  exact (by decide : ((-3 : ℤ) : ZMod 9) ≠ 0)
    (markTarget.injective (h.trans (map_zero markTarget).symm))

private abbrev observeRaw : ZMod (3 ^ 7) →+* ZMod 27 :=
  ZMod.castHom (by decide : 27 ∣ 3 ^ 7) _

private theorem observeDivisible (a : ZMod (3 ^ 7)) (h : (3 : ZMod (3 ^ 7)) ^ 3 ∣ a) :
    observeRaw a = 0 := by
  obtain ⟨b, rfl⟩ := h
  have h3 : observeRaw (3 : ZMod (3 ^ 7)) = 3 := map_natCast observeRaw 3
  rw [map_mul, map_pow, h3]
  exact zero_mul _

private def observeRepresentative : primePowerOrderIdeal 3 7 3 →+ ZMod 27 :=
  observeRaw.toAddMonoidHom.comp (primePowerOrderIdeal 3 7 3).toAddSubgroup.subtype

private def observe : target →+ ZMod 27 :=
  QuotientAddGroup.lift (primePowerOrderSubgroup 3 7 1 3) observeRepresentative (by
    intro a ha
    have hd : (3 : ZMod (3 ^ 7)) ^ 4 ∣ a.val := Ideal.mem_span_singleton.mp ha
    exact observeDivisible a.val ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans hd))

private theorem observe_representative (a : primePowerOrderIdeal 3 7 3) :
    observe (QuotientAddGroup.mk' (primePowerOrderSubgroup 3 7 1 3) a) = observeRaw a.val := rfl

private theorem observe_image (x : source) : observe (reduce x) = 0 := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (primePowerOrderSubgroup 3 9 1 3) x
  unfold reduce primePowerOrderQuotientModulusReduction
  rw [QuotientAddGroup.map_mk']
  change observe (QuotientAddGroup.mk' (primePowerOrderSubgroup 3 7 1 3)
    (primePowerOrderIdealModulusReduction drop 3 a)) = 0
  rw [observe_representative]
  apply observeDivisible
  have ha : (3 : ZMod (3 ^ 9)) ^ 3 ∣ a.val := Ideal.mem_span_singleton.mp a.property
  have hb := map_dvd (ZMod.castHom (Nat.pow_dvd_pow 3 drop) (ZMod (3 ^ 7))) ha
  have hc : ZMod.castHom (Nat.pow_dvd_pow 3 drop) (ZMod (3 ^ 7)) (3 : ZMod (3 ^ 9)) = 3 :=
    map_natCast _ 3
  rw [map_pow, hc] at hb
  exact hb

private theorem observe_target_generator : observe (markTarget 1) = 9 := by
  rw [show markTarget 1 = QuotientAddGroup.mk' (primePowerOrderSubgroup 3 7 1 3)
    (1 • primePowerOrderGenerator 3 7 3) from primePowerOrderQuotientEquiv_intCast
      primeThree orders (1 : ℤ), observe_representative]
  change observeRaw ((1 : ℤ) • ((3 : ZMod (3 ^ 7)) ^ 2)) = _
  have h3 : observeRaw (3 : ZMod (3 ^ 7)) = 3 := map_natCast observeRaw 3
  rw [one_zsmul, map_pow, h3]
  decide

example : ¬ ∃ x : source, reduce x = markTarget 1 := by
  rintro ⟨x, hx⟩
  have h := congrArg observe hx
  rw [observe_image, observe_target_generator] at h
  exact (by decide : (0 : ZMod 27) ≠ 9) h

private abbrev saturatedReduction : source →+ PrimePowerOrderQuotient 3 3 1 3 :=
  primePowerOrderQuotientModulusReduction (by decide : 3 ≤ 9)

example (x : source) : saturatedReduction x = 0 := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (primePowerOrderSubgroup 3 9 1 3) x
  unfold saturatedReduction primePowerOrderQuotientModulusReduction
  rw [QuotientAddGroup.map_mk']
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  let f := ZMod.castHom (Nat.pow_dvd_pow 3 (by decide : 3 ≤ 9)) (ZMod (3 ^ 3))
  have ha : (3 : ZMod (3 ^ 9)) ^ 3 ∣ a.val := Ideal.mem_span_singleton.mp a.property
  have hb := map_dvd f ha
  have h3 : f (3 : ZMod (3 ^ 9)) = 3 := map_natCast f 3
  rw [map_pow, h3, show (3 : ZMod (3 ^ 3)) ^ 3 = 0 by decide, zero_dvd_iff] at hb
  change f a.val ∈ primePowerOrderIdeal 3 3 1
  rw [hb]
  exact (primePowerOrderIdeal 3 3 1).zero_mem

example : primePowerOrderQuotientEquiv (n := 3) primeThree orders 1 ≠ 0 := by
  let marker := primePowerOrderQuotientEquiv (n := 3) primeThree orders
  intro h
  exact (by decide : (1 : ZMod 3) ≠ 0) (marker.injective (h.trans (map_zero marker).symm))

end PrimePowerOrderQuotientModulusReductionTest
