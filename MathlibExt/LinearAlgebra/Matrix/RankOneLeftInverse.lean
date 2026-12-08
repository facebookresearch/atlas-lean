/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Tactic.Ring

/-!
# A rank-one matrix with a left inverse has size at most one

If `B i j = c * w i * w j` (a symmetric rank-at-most-one matrix) and `C * B = 1` for some `C`, then the
size `d` is at most `1`.

## Main declarations

* `Matrix.le_one_of_mul_eq_one_of_eq_mul_mul`
-/

@[expose] public section

open scoped BigOperators

namespace Matrix

/-- If `B i j = c * w i * w j` has a left inverse `C`, then `d ≤ 1`. -/
theorem le_one_of_mul_eq_one_of_eq_mul_mul
    {k : Type*} [Field k] {d : ℕ}
    (B C : Matrix (Fin d) (Fin d) k) (c : k) (w : Fin d → k)
    (hleft : C * B = 1)
    (hconstant : ∀ i j, B i j = c * w i * w j) :
    d ≤ 1 := by
  by_contra hd
  have hd2 : 2 ≤ d := by
    omega
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by
    simp [i, j]
  have hformula (a b : Fin d) :
      (C * B) a b =
        (∑ x : Fin d, C a x * (c * w x)) * w b := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hconstant x b]
    ring
  have hii :
      (∑ x : Fin d, C i x * (c * w x)) * w i = 1 := by
    rw [← hformula i i, hleft]
    simp
  have hij0 :
      (∑ x : Fin d, C i x * (c * w x)) * w j = 0 := by
    rw [← hformula i j, hleft]
    simp [hij]
  have ha :
      (∑ x : Fin d, C i x * (c * w x)) ≠ 0 := by
    intro ha
    rw [ha, zero_mul] at hii
    exact zero_ne_one hii
  have hwj : w j = 0 := by
    exact (mul_eq_zero.mp hij0).resolve_left ha
  have hjj :
      (∑ x : Fin d, C j x * (c * w x)) * w j = 1 := by
    rw [← hformula j j, hleft]
    simp
  rw [hwj, mul_zero] at hjj
  exact zero_ne_one hjj

end Matrix
