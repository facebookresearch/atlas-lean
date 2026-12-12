/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic

/-!
# Characteristic-two characters of even cyclic groups

Evaluation at the actual cyclic generator identifies homomorphisms from
ZMod n to F2 with F2 when 2 divides n. The inverse sends x to its residue
modulo two times the prescribed generator value. Equality is proved on
integer representatives, not by a supplied character isomorphism.
-/

@[expose] public noncomputable section

namespace groupCohomology

/-- The two-element character coordinate, with its actual inverse residue map. -/
def evenCyclicCharacters (n : ℕ) (hn : 2 ∣ n) : (ZMod n →+ ZMod 2) ≃+ ZMod 2 where
  toFun f := f 1
  invFun a := {
    toFun x := (ZMod.castHom hn (ZMod 2)) x * a
    map_zero' := by rw [map_zero, zero_mul]
    map_add' := by intro x y; rw [map_add, add_mul] }
  left_inv f := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
    change (ZMod.castHom hn (ZMod 2)) (m : ZMod n) * f 1 = f (m : ZMod n)
    rw [map_intCast]
    simpa only [zsmul_eq_mul, mul_one] using (f.map_zsmul m (1 : ZMod n)).symm
  right_inv a := by
    change (ZMod.castHom hn (ZMod 2)) (1 : ZMod n) * a = a
    rw [map_one, one_mul]
  map_add' f g := rfl

@[simp]
lemma evenCyclicCharacters_apply (n : ℕ) (hn : 2 ∣ n) (f : ZMod n →+ ZMod 2) :
    evenCyclicCharacters n hn f = f 1 := rfl

end groupCohomology
