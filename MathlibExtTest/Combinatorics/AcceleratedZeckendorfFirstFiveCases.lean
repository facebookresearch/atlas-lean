/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AcceleratedZeckendorfGame

/-! # Boundary and move checks for the first five Accelerated Zeckendorf cases -/

namespace MetaMathlibExt

open Finsupp

-- At the first weight where the additional two-pair combine is legal, it leaves three threes.
example : AccelZeckMove (single 1 2 + single 2 2 + single 3 1) (single 3 3) := by
  refine ⟨2, by decide, Or.inl ⟨2, by decide, by simp, by simp, ?_⟩⟩
  ext i
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, single_apply]
  split_ifs <;> omega

-- Splitting two of the three threes reaches the same position used in the one-pair branch.
example : AccelZeckMove (single 3 3) (single 1 1 + single 3 1 + single 4 1) := by
  refine ⟨1, by decide, Or.inr (Or.inr (Or.inr ⟨3, by decide, by simp, ?_⟩))⟩
  ext i
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, single_apply]
  split_ifs <;> omega

example (h : AccelZeckLosing (single 1 12)) : AccelZeckLosing (single 3 4) := by
  simpa using accelZeck_conjecture17_le_five 12 h 4 (by decide) (by decide) (by decide)

example (n : ℕ) (h : AccelZeckLosing (single 1 (n + 15))) :
    AccelZeckLosing (single 3 5 + single 1 n) := by
  simpa using accelZeck_conjecture17_le_five (n + 15) h 5 (by decide) (by decide) (by omega)

end MetaMathlibExt
