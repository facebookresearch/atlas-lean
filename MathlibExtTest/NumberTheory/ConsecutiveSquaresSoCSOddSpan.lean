/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConsecutiveSquaresSoCSOddSpan

namespace MathlibExtTest.NumberTheory.ConsecutiveSquaresSoCSOddSpan

open MetaMathlibExt

-- For `N = 3` the theorem yields a solution of span `3` and two distinct solutions with odd
-- span in its plane.
example :
    ∃ a b c x₁ y₁ z₁ x₂ y₂ z₂ : ℤ, IsSoCSSolution a b c ∧ c - a = 3 ∧
      IsSoCSSolution x₁ y₁ z₁ ∧ IsSoCSSolution x₂ y₂ z₂ ∧ Odd (z₁ - x₁) ∧ Odd (z₂ - x₂) ∧
      (b - c) * x₁ + (c - a) * y₁ + (a - b) * z₁ = 0 ∧
      (b - c) * x₂ + (c - a) * y₂ + (a - b) * z₂ = 0 ∧ (x₁, y₁, z₁) ≠ (x₂, y₂, z₂) := by
  obtain ⟨a, b, c, hsol, hspan, f, hinj, hf⟩ := soCS_odd_span 3 ⟨1, rfl⟩ le_rfl
  obtain ⟨hsol0, hodd0, hplane0⟩ := hf 0
  obtain ⟨hsol1, hodd1, hplane1⟩ := hf 1
  have hne : ((f 0).1, (f 0).2.1, (f 0).2.2) ≠ ((f 1).1, (f 1).2.1, (f 1).2.2) := by
    rintro hcon
    have e0 : f 0 = ((f 0).1, (f 0).2.1, (f 0).2.2) := rfl
    have e1 : f 1 = ((f 1).1, (f 1).2.1, (f 1).2.2) := rfl
    have h01 : (0 : ℕ) ≠ 1 := by decide
    exact h01 (hinj (e0.trans (hcon.trans e1.symm)))
  exact ⟨a, b, c, (f 0).1, (f 0).2.1, (f 0).2.2, (f 1).1, (f 1).2.1, (f 1).2.2,
    hsol, hspan, hsol0, hsol1, hodd0, hodd1, hplane0, hplane1, hne⟩

-- For `N = 5` the family gives infinitely many solutions with odd span in the same plane.
example : {t : ℤ × ℤ × ℤ | ∃ a b c : ℤ, IsSoCSSolution a b c ∧ c - a = 5 ∧
    IsSoCSSolution t.1 t.2.1 t.2.2 ∧ Odd (t.2.2 - t.1) ∧
    (b - c) * t.1 + (c - a) * t.2.1 + (a - b) * t.2.2 = 0}.Infinite := by
  obtain ⟨a, b, c, hsol, hspan, f, hinj, hf⟩ := soCS_odd_span 5 ⟨2, rfl⟩ (by decide)
  refine Set.infinite_of_injective_forall_mem (f := f) hinj fun n => ?_
  obtain ⟨hsoln, hoddn, hplanen⟩ := hf n
  exact ⟨a, b, c, hsol, hspan, hsoln, hoddn, hplanen⟩

end MathlibExtTest.NumberTheory.ConsecutiveSquaresSoCSOddSpan
