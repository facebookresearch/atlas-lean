/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA103662.Statement

open OpenConjectures.NumberTheory.OeisA103662



example : IsValidZerolessPower 4 2 := by unfold IsValidZerolessPower; decide
example : ¬ IsValidZerolessPower 10 2 := by unfold IsValidZerolessPower; decide
example : ¬ IsValidZerolessPower 4 1 := by unfold IsValidZerolessPower; decide

example (h : noZerolessFortiethPower) (b : ℕ) (hb : 1 < b) : 0 ∈ Nat.digits 10 (b^40) := by
  by_contra hz
  exact h ⟨b, hb, hz⟩
