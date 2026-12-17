/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.ArmstrongColumnBounds

/-! # Armstrong relation column-value lower bounds -/

namespace Cslib.Databases.ArmstrongColumnBoundsTests

example {r : Set (Fin 2 → ℕ)}
    (hr : ∀ f : FD (Fin 2), f.HoldsIn r ↔ Entails {⟨{0}, {1}⟩} f) :
    ∃ x ∈ r, ∃ y ∈ r, ∃ z ∈ r, x 0 ≠ y 0 ∧ x 0 ≠ z 0 ∧ y 0 ≠ z 0 :=
  armstrong_two_attributes_three_values hr

example {r : Set (Fin 3 → ℕ)}
    (hr : ∀ f : FD (Fin 3), f.HoldsIn r ↔ Entails {⟨{0}, {1, 2}⟩} f) :
    ∃ p ∈ r, ∃ q ∈ r, ∃ x ∈ r, ∃ y ∈ r,
      p 0 ≠ q 0 ∧ p 0 ≠ x 0 ∧ p 0 ≠ y 0 ∧ q 0 ≠ x 0 ∧ q 0 ≠ y 0 ∧ x 0 ≠ y 0 :=
  armstrong_three_attributes_four_values hr

-- The A column cannot be confined to two values in an Armstrong relation for A → B.
example {r : Set (Fin 2 → ℕ)} (h : ∀ t ∈ r, t 0 < 2) :
    ¬ (∀ f : FD (Fin 2), f.HoldsIn r ↔ Entails {⟨{0}, {1}⟩} f) := by
  intro hr
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := armstrong_two_attributes_three_values hr
  have bx := h x hx
  have by' := h y hy
  have bz := h z hz
  omega

-- The A column cannot be confined to three values in an Armstrong relation for A → BC.
example {r : Set (Fin 3 → ℕ)} (h : ∀ t ∈ r, t 0 < 3) :
    ¬ (∀ f : FD (Fin 3), f.HoldsIn r ↔ Entails {⟨{0}, {1, 2}⟩} f) := by
  intro hr
  obtain ⟨p, hp, q, hq, x, hx, y, hy, hpq, hpx, hpy, hqx, hqy, hxy⟩ :=
    armstrong_three_attributes_four_values hr
  have bp := h p hp
  have bq := h q hq
  have bx := h x hx
  have by' := h y hy
  omega

end Cslib.Databases.ArmstrongColumnBoundsTests
