/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FifthCayleyTransformOrderInTheRealTwentiethCyclotomicField

open Polynomial UniqueFactorizationMonoid

example :
    let p11 : Fact (Nat.Prime 11) := ⟨by decide⟩
    (normalizedFactors (X ^ 4 - 10 * X ^ 2 + 5 : (ZMod 3)[X])).card = 1 ∧
      (normalizedFactors (X ^ 4 - 10 * X ^ 2 + 5 : (ZMod 11)[X])).card = 2 ∧
      ∀ a : ZMod 19, a ^ 4 - 10 * a ^ 2 + 5 = 0 ↔ a = 2 ∨ a = 5 ∨ a = 14 ∨ a = 17 := by
  intro p11
  obtain ⟨_, _, _, _, _, h⟩ :=
    MetaMathlibExt.fifth_cayley_transform_order_in_the_real_twentieth_cyclotomic_field
  have good := h.2.2.2.2.2.2.2.2.2.2.2.1
  let p3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have A := (good 3 (by decide) (by decide)).2.2
  have B := (good 11 (by decide) (by decide)).2.2
  have o4 : orderOf (2 : ZMod 5) = 4 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    intro p hp hd
    let i : Fin 5 := ⟨p, by have := Nat.le_of_dvd (by decide : 0 < 4) hd; omega⟩
    have e : p = 2 := (by decide : ∀ i : Fin 5, i.val.Prime → i.val ∣ 4 → i.val = 2) i hp hd
    subst p
    decide
  have o2 : orderOf (4 : ZMod 5) = 2 := orderOf_eq_prime (by decide) (by decide)
  change _ * orderOf (2 : ZMod 5) = 4 at A
  change _ * orderOf (4 : ZMod 5) = 4 at B
  rw [o4] at A
  rw [o2] at B
  exact ⟨by omega, by omega, by decide +kernel⟩
