/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.ZModPowerLiftObstruction

/-! # A sharp cubic obstruction in reduction from modulus 81 to modulus 27 -/

noncomputable section

open Ideal.Quotient ZMod

namespace ZModPowerLiftObstructionTest

private abbrev I : Ideal (ZMod 81) := powerLiftIdeal 3 3
private abbrev e : (ZMod 81 ⧸ I) ≃+* ZMod 27 := powerLiftQuotientEquiv 3 3

private theorem readThree : e (mk I 3) = 3 := by
  rw [powerLiftQuotientEquiv_mk]
  exact map_natCast (powerLiftReduction 3 3) 3

private theorem readThirty : e (mk I 30) = 3 := by
  rw [powerLiftQuotientEquiv_mk]
  exact (map_natCast (powerLiftReduction 3 3) 30).trans (by decide)

example : e.symm 3 = mk I 30 := by
  apply e.injective
  rw [RingEquiv.apply_symm_apply, readThirty]

private theorem sameClass : mk I (30 : ZMod 81) = mk I (3 : ZMod 81) :=
  e.injective (readThirty.trans readThree.symm)

example : (30 : ZMod 81) ≠ 3 := by decide
example : (3 : ZMod 81) ^ 3 = 27 := by decide
example : (30 : ZMod 81) ^ 3 = 27 := by decide
example : (27 : ZMod 81) ≠ 0 := by decide

example : e ((mk I 3) ^ 2) = 9 := by
  rw [map_pow, readThree]
  decide

example : (mk I 3) ^ 2 ≠ 0 := powerLiftClass_pred_pow_ne_zero (p := 3) (d := 3) (by decide)
  (by decide)

example : (mk I 3) ^ 3 = 0 := powerLiftClass_pow 3 3

example : (30 : ZMod 81) ^ 3 = (3 : ZMod 81) ^ 3 :=
  pow_eq_of_powerLiftClass_eq (p := 3) (d := 3) (by decide) 30 sameClass

example : ¬ ∃ a : ZMod 81, mk I a = mk I 3 ∧ a ^ 3 = 0 := by
  rintro ⟨a, ha, hz⟩
  exact pow_ne_zero_of_powerLiftClass_eq (p := 3) (d := 3) (by decide) (by decide) a ha hz

example : I ^ 2 = ⊥ := powerLiftIdeal_sq 3 3 (by decide)

end ZModPowerLiftObstructionTest
