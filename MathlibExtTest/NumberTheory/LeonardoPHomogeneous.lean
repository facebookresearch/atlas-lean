/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeonardoPHomogeneous

open MathlibExt.NumberTheory.LeonardoPWanted

-- Compute the endpoints of both initial windows and check the first recurrence step.
example : leonardoPK 3 3 0 = 1 ∧ leonardoPK 3 3 3 = 1 ∧
    leonardoPK 3 3 4 = 5 ∧ leonardoPK 3 3 6 = 13 ∧
    leonardoPK 3 3 7 = leonardoPK 3 3 6 + leonardoPK 3 3 4 - leonardoPK 3 3 0 := by
  have h0 := leonardoPK_of_le 3 3 0 (by decide)
  have h1 := leonardoPK_of_le 3 3 1 (by decide)
  have h2 := leonardoPK_of_le 3 3 2 (by decide)
  have h3 := leonardoPK_of_le 3 3 3 le_rfl
  have h4 : leonardoPK 3 3 4 = 5 := calc
    _ = leonardoPK 3 3 3 + leonardoPK 3 3 0 + 3 := leonardoPK_recurrence 3 3 0
    _ = 5 := by
      rw [h3, h0]
      decide
  have h5 : leonardoPK 3 3 5 = 9 := calc
    _ = leonardoPK 3 3 4 + leonardoPK 3 3 1 + 3 := leonardoPK_recurrence 3 3 1
    _ = 9 := by
      rw [h4, h1]
      decide
  have h6 : leonardoPK 3 3 6 = 13 := calc
    _ = leonardoPK 3 3 5 + leonardoPK 3 3 2 + 3 := leonardoPK_recurrence 3 3 2
    _ = 13 := by
      rw [h5, h2]
      decide
  refine ⟨h0, h3, h4, h6, ?_⟩
  calc
    leonardoPK 3 3 7 = leonardoPK 3 3 6 + leonardoPK 3 3 3 + 3 := leonardoPK_recurrence 3 3 3
    _ = leonardoPK 3 3 6 + leonardoPK 3 3 4 - leonardoPK 3 3 0 := by
      rw [h6, h3, h4, h0]
      decide

-- Use the public theorem at the least admissible p and n.
example : leonardoPK 1 1 3 = leonardoPK 1 1 2 + leonardoPK 1 1 2 - leonardoPK 1 1 0 :=
  (MetaMathlibExt.leonardoPK_self_homogeneous 1 le_rfl).1 3 (by decide)
