/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiveAdicSquareRootsOfSixDigits

open MetaMathlibExt

example : letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ x : ℤ_[5], x ^ 2 = 6 ∧ PadicInt.toZModPow 4 x = 109 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨u, h, _, hn, _⟩ := five_adic_square_roots_of_six_digits
  exact ⟨-u, by simpa using h, hn⟩
