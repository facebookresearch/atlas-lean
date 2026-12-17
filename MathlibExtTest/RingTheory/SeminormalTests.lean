/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Seminormal
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Tests for seminormal rings in the sense of Swan

* Every field is seminormal: for `u ^ 3 = v ^ 2` take `a = v / u`, or `a = 0` when `u = 0`.
* `ZMod 4` is not: `0 ^ 3 = 2 ^ 2`, but no `a` has `a ^ 2 = 0` and `a ^ 3 = 2`.
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.Seminormal

-- Every field is seminormal in the sense of Swan.
example (K : Type*) [Field K] : IsSwanSeminormal K := by
  intro u v h
  by_cases hu : u = 0
  · subst hu
    have hv : v = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [← h]; ring)
    exact ⟨0, by ring, by rw [hv]; ring⟩
  · have hv : v ≠ 0 := by
      rintro rfl
      exact hu (pow_eq_zero_iff three_ne_zero |>.1 (by rw [h]; ring))
    refine ⟨v / u, ?_, ?_⟩
    · rw [div_pow, ← h]
      field_simp
    · rw [div_pow, h]
      field_simp

-- `ZMod 4` is not seminormal in the sense of Swan.
example : ¬ IsSwanSeminormal (ZMod 4) := by
  intro h
  obtain ⟨a, ha2, ha3⟩ := h 0 2 (by decide)
  have key : ∀ a : ZMod 4, ¬ (a ^ 2 = 0 ∧ a ^ 3 = 2) := by decide
  exact key a ⟨ha2, ha3⟩

end MathlibExtTest.RingTheory.Seminormal
