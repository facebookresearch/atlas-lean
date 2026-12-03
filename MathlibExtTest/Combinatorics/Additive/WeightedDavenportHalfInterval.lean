/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.WeightedDavenportHalfInterval
import Mathlib.Data.ZMod.Basic

open MetaMathlibExt

-- A start beyond the modulus gives the three nonzero weights `3, 4, 5` modulo six.
example : (Finset.range (6 ⌈/⌉ 2)).image (fun i => (9 + i) % 6) = {3, 4, 5} := by
  decide

-- The singleton at `1` gives the lower bound. A proper-order entry has a singleton witness,
-- but the full-order pair `(1, 5)` needs both entries.
example : (∀ a ∈ ({3, 4, 5} : Finset ℕ), a • (1 : ZMod 6) ≠ 0) ∧
    (3 • (2 : ZMod 6) = 0) ∧
    (∀ a ∈ ({3, 4, 5} : Finset ℕ), a • (5 : ZMod 6) ≠ 0) ∧
    (3 • (1 : ZMod 6) + 3 • (5 : ZMod 6) = 0) := by
  decide

-- For the pair `(1, 1)` modulo five, rounding down would lose every zero-sum witness.
example : (Finset.range (5 ⌈/⌉ 2)).image (fun i => (1 + i) % 5) = {1, 2, 3} ∧
    (∀ a ∈ ({1, 2} : Finset ℕ), ∀ b ∈ ({1, 2} : Finset ℕ),
      a • (1 : ZMod 5) + b • (1 : ZMod 5) ≠ 0) ∧
    (2 • (1 : ZMod 5) + 3 • (1 : ZMod 5) = 0) := by
  decide

example : weightedDavenport {3, 4, 5} (ZMod 6) = 2 := by
  have hweights : (Finset.range (6 ⌈/⌉ 2)).image (fun i => (9 + i) % 6) = {3, 4, 5} := by
    decide
  simpa only [hweights, Nat.cast_ofNat] using
    weightedDavenport_zmod_arithmeticProgression 6 9 (by decide) (by rw [hweights]; decide)
