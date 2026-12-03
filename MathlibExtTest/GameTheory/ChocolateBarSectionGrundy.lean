/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NimPassGrundy

/-! # Checks of the section-wise chocolate-bar characterization -/

namespace MetaMathlibExt

-- The height comes from the first axis, while the second axis still contributes to the xor.
example : heightChocolateBarGrundy (fun v : Fin 2 → ℕ ↦ v 0 / 2) ![5, 3] 2 = 4 := by
  have hmono : Monotone (fun p : ℕ × ℕ ↦ p.1 / 2) :=
    fun _ _ h ↦ Nat.div_le_div_right h.1
  have h := (sections_hasNSProperty_iff_heightChocolateBarGrundy_eq_xor hmono).mp
    ⟨fun n ↦ hasNSProperty_const (n / 2), fun _ ↦ by
      simpa using (hasNSProperty_div_two_pow (m := 1) (by decide))⟩ 5 3 2 (by decide)
  exact h

-- The other axis also contributes when the first axis determines no part of the height.
example : heightChocolateBarGrundy (fun v : Fin 2 → ℕ ↦ v 1 / 2) ![6, 5] 2 = 1 := by
  have hmono : Monotone (fun p : ℕ × ℕ ↦ p.2 / 2) :=
    fun _ _ h ↦ Nat.div_le_div_right h.2
  have h := (sections_hasNSProperty_iff_heightChocolateBarGrundy_eq_xor hmono).mp
    ⟨fun _ ↦ by simpa using (hasNSProperty_div_two_pow (m := 1) (by decide)),
      fun n ↦ hasNSProperty_const (n / 2)⟩ 6 5 2 (by decide)
  exact h

-- An identity section violates NS, so there cannot be a uniform xor formula on legal bars.
example : ¬ ∀ w x y : ℕ, y ≤ x →
    heightChocolateBarGrundy (fun v : Fin 2 → ℕ ↦ v 1) ![w, x] y = w ^^^ x ^^^ y := by
  intro h
  have hmono : Monotone (fun p : ℕ × ℕ ↦ p.2) := fun _ _ hp ↦ hp.2
  exact not_hasNSProperty_id
    (((sections_hasNSProperty_iff_heightChocolateBarGrundy_eq_xor hmono).mpr h).1 0)

end MetaMathlibExt
