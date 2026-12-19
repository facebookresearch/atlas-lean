/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomMaskLawCriterion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (u : Finset (Fin n) → ℝ) (hne : u ∅ ≠ 1) :
    ¬ ∃! p : Finset (Fin n) → ℝ, (∀ R, 0 ≤ p R) ∧ (∑ R, p R) = 1 ∧
      (fun S => ∑ R with S ⊆ R, p R) = u := by
  intro law
  exact hne (((random_mask_law_criterion u).2.2.1.mp law).1)
