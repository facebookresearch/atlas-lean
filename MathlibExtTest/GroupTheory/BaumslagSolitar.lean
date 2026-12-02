/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BaumslagSolitarGenerators
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Ring

/-! # Regression tests for Baumslag–Solitar groups -/

open MetaMathlibExt MetaMathlibExt.BaumslagSolitar

-- In BS(1,1), the two generators can be sent to the two independent coordinate vectors.
example : ∃! f : BaumslagSolitar 1 1 →* Multiplicative (ℤ × ℤ),
    f (of 1 1 0) = Multiplicative.ofAdd (1, 0) ∧
      f (of 1 1 1) = Multiplicative.ofAdd (0, 1) := by
  apply existsUnique_hom
  simp [mul_assoc]

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def translation : Equiv.Perm (ZMod 7) := Equiv.addLeft 1
private def doubling : Equiv.Perm (ZMod 7) := Equiv.mulLeft₀ 2 (by decide)

-- Doubling conjugates translation by one to translation by two, not by four. Testing an
-- asymmetric pair distinguishes the order of the parameters and the direction of conjugation.
example : ∃! f : BaumslagSolitar 1 2 →* Equiv.Perm (ZMod 7),
    f (of 1 2 0) = translation ∧ f (of 1 2 1) = doubling := by
  apply existsUnique_hom
  apply mul_inv_eq_iff_eq_mul.mpr
  ext z
  change 2 * (1 + z) = 1 + (1 + 2 * z)
  ring

example : doubling * translation ^ 2 * doubling⁻¹ ≠ translation := by
  intro h
  have hzero := congrArg (fun p : Equiv.Perm (ZMod 7) ↦ p 0) (mul_inv_eq_iff_eq_mul.mp h)
  exact (by decide : (4 : ZMod 7) ≠ 1) hzero

-- Client: the equation at a second unequal parameter pair has the indicated orientation.
example : of 2 3 1 * of 2 3 0 ^ (2 : ℕ) = of 2 3 0 ^ (3 : ℕ) * of 2 3 1 := by
  apply mul_inv_eq_iff_eq_mul.mp
  exact conj_pow 2 3
