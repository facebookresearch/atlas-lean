/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperLeonardoSmallOrderRecurrences

namespace MetaMathlibExt

-- Check all three recurrences at index four, including the quadratic correction.
example : hyperLeonardo 0 4 = 9 ∧ hyperLeonardo 1 4 = 19 ∧ hyperLeonardo 2 4 = 37 := by
  obtain ⟨h₀, _, _, h₁, _, _, h₂, _, _⟩ := hyperLeonardo_recurrence_small_order
  exact ⟨h₀ 2, h₁ 2, h₂ 2⟩

example : hyperLeonardo 2 0 = 1 ∧ hyperLeonardo 2 1 = 3 := by
  obtain ⟨_, _, _, _, _, _, _, h₀, h₁⟩ := hyperLeonardo_recurrence_small_order
  exact ⟨h₀, h₁⟩

end MetaMathlibExt
