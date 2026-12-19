/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NinthCyclotomicSexticCriterion
import Mathlib.Tactic.NormNum.Prime

/-! Each branch of the criterion: the exceptional prime `3`, a prime with no root, and one prime in
each of the two residue classes `1` and `8` modulo `9`. -/

/-- At `p = 3` the criterion gives a root, and `1` is one. -/
example : ∃ x : ZMod 3, x^6-3*x^2-1=0 :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  (ZMod.sextic_ninth_cyclotomic_prime_root_criterion 3).mpr (Or.inl rfl)

example : (1 : ZMod 3)^6-3*1^2-1=0 := by decide

/-- At `p = 2` there is no root, since `2` is neither `3` nor `±1` modulo `9`. -/
example : ¬∃ x : ZMod 2, x^6-3*x^2-1=0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [ZMod.sextic_ninth_cyclotomic_prime_root_criterion]; decide

/-- At `p = 17 ≡ -1 (mod 9)` the criterion gives a root, and `2` is one. -/
example : ∃ x : ZMod 17, x^6-3*x^2-1=0 :=
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  (ZMod.sextic_ninth_cyclotomic_prime_root_criterion 17).mpr (by decide)

example : (2 : ZMod 17)^6-3*2^2-1=0 := by decide

/-- At `p = 19 ≡ 1 (mod 9)` the criterion gives a root, and `4` is one. -/
example : ∃ x : ZMod 19, x^6-3*x^2-1=0 :=
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  (ZMod.sextic_ninth_cyclotomic_prime_root_criterion 19).mpr (by decide)

example : (4 : ZMod 19)^6-3*4^2-1=0 := by decide

#print axioms ZMod.sextic_ninth_cyclotomic_prime_root_criterion
