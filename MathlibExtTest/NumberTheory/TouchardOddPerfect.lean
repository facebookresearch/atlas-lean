/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TouchardOddPerfect

open MetaMathlibExt

-- A conditional obstruction; no odd perfect number is assumed to exist.
example {n : ℕ} (hn : n % 36 = 21) : ¬ n.Perfect := by
  intro h
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  rcases touchard_odd_perfect ho h with h₁ | h₂ <;> omega
