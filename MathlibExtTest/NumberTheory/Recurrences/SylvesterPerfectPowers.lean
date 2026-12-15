/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SylvesterPerfectPowers

open MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted

example (k : ℕ) (hk : 2 ≤ k) : sylvesterNumber 4 ≠ k ^ 5 :=
  fun h ↦ sylvester_not_perfect_power 4 ⟨k, 5, hk, by decide, h⟩

#print axioms MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted.sylvester_not_perfect_power
