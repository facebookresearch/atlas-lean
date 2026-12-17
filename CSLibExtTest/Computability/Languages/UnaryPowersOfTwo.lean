/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.UnaryPowersOfTwo

open Cslib.Decidability (unaryLang)

-- The exponent starts at zero, so the one-letter word is accepted.
example : [()] ∈ unaryLang {m | ∃ k : ℕ, m = 2 ^ k} := ⟨0, rfl⟩

example : [] ∉ unaryLang {m | ∃ k : ℕ, m = 2 ^ k} := by
  rintro ⟨k, hk⟩
  exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ k)) hk.symm

example : ¬ (unaryLang {m | ∃ k : ℕ, m = 2 ^ k}).IsRegular :=
  Cslib.Language.not_isRegular_unaryPowersOfTwo
