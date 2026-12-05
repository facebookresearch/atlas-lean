/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.LahNumberRecurrence

namespace MetaMathlibExt

open Nat

-- The diagonal and the vanishing above it.
example : unsignedLahNumber 5 5 = 1 := unsignedLahNumber_self 5
example : unsignedLahNumber 3 4 = 0 := unsignedLahNumber_eq_zero_of_lt (by decide)
example : 0 < unsignedLahNumber 6 3 := unsignedLahNumber_pos (by decide) (by decide)

-- The cleared closed form at `L(4, 2) = 36`: `36 · 2! = C(3, 1) · 4!`.
example : unsignedLahNumber 4 2 * 2 ! = Nat.choose 3 1 * 4 ! :=
  unsignedLahNumber_succ_succ_mul_factorial 3 1
example : unsignedLahNumber 4 2 * 2 ! = 72 := rfl

-- The recurrence in `k` at `n = 4`, `k = 2`: `(4 - 2) · 36 = 2 · 3 · 12`.
example : (4 - 2) * unsignedLahNumber 4 2 = 2 * (2 + 1) * unsignedLahNumber 4 (2 + 1) :=
  sub_mul_unsignedLahNumber 4 2
example : (4 - 2) * unsignedLahNumber 4 2 = 72 ∧ 2 * 3 * unsignedLahNumber 4 3 = 72 :=
  ⟨rfl, rfl⟩
-- Both sides vanish for `k ≥ n` and for `k = 0`.
example : (3 - 5) * unsignedLahNumber 3 5 = 5 * 6 * unsignedLahNumber 3 6 :=
  sub_mul_unsignedLahNumber 3 5
example : (3 - 0) * unsignedLahNumber 3 0 = 0 * 1 * unsignedLahNumber 3 1 :=
  sub_mul_unsignedLahNumber 3 0

-- The recurrence in `n` at `n = 3`, `k = 2`: `(4 - 2) · 36 = 4 · 3 · 6`.
example : (3 + 1 - 2) * unsignedLahNumber (3 + 1) 2 = (3 + 1) * 3 * unsignedLahNumber 3 2 :=
  sub_mul_unsignedLahNumber_succ 3 2
example : (3 + 1 - 2) * unsignedLahNumber (3 + 1) 2 = 72 ∧ 4 * 3 * unsignedLahNumber 3 2 = 72 :=
  ⟨rfl, rfl⟩

#print axioms unsignedLahNumber_succ_succ_mul_factorial
#print axioms unsignedLahNumber_pos
#print axioms sub_mul_unsignedLahNumber
#print axioms sub_mul_unsignedLahNumber_succ

end MetaMathlibExt
