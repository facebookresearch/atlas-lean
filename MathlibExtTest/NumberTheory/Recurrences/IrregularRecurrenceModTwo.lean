/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceModTwo

open MetaMathlibExt

-- The constant odd sequence is irregular for the coefficients 2 and -1.
example : ¬ IsRegularMod (fun _ => (1 : ℤ)) 2 ∧
    ((2 : ℤ) ∣ (2 : ℤ) ^ 2 + 4 * (-1) ∧ ∀ _ : ℕ, ¬ (2 : ℤ) ∣ (1 : ℤ)) := by
  have h := not_isRegularMod_two_iff (a := 2) (b := -1) (w := fun _ => 1)
    (fun _ => by decide) (by decide) (by decide)
  have hi := h.1.mpr (by decide)
  exact ⟨hi, h.2 hi⟩

-- The alternating recurrence with initial terms 0 and 1 is regular.
example : IsRegularMod (fun n : ℕ => ((n % 2 : ℕ) : ℤ)) 2 := by
  let w (n : ℕ) : ℤ := ↑(n % 2)
  change IsRegularMod w 2
  have hw (n : ℕ) : w (n + 2) = 0 * w (n + 1) + 1 * w n := by
    simp [w]
  have h := not_isRegularMod_two_iff hw (by decide) (by decide)
  intro hi
  have hirr : ¬ IsRegularMod w 2 := fun hreg => hreg hi
  exact (h.1.mp hirr).2.2.1 (by decide)
