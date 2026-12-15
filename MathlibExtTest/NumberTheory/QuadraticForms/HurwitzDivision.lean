/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.HurwitzDivision

open Quaternion

-- The center of the integer cube belongs to the second coset.
example : (⟨1/2, 1/2, 1/2, 1/2⟩ : Quaternion ℚ) ∈ hurwitzOrder :=
  (mem_hurwitzOrder_iff _).2 (.inr ⟨0, 0, 0, 0, by ext <;> norm_num⟩)

-- On the order itself, the quotient and remainder can be taken as ring elements.
example (a b : hurwitzOrder) (hb : b ≠ 0) : ∃ q r : hurwitzOrder, a = b * q + r ∧
    normSq (r : Quaternion ℚ) < normSq (b : Quaternion ℚ) := by
  obtain ⟨q, hq, r, hr, he, hn⟩ := exists_hurwitz_division a.2 b.2
    (fun h => hb (Subtype.ext h))
  exact ⟨⟨q, hq⟩, ⟨r, hr⟩, Subtype.ext he, hn⟩

#print axioms Quaternion.exists_hurwitz_normSq_sub_le_half
#print axioms Quaternion.exists_hurwitz_division
