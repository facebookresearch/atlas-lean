/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.PairwiseFilterBlocker
import Mathlib.Tactic.NormNum

/-! The middle vertex of a three-vertex path is blocked by the right endpoint; the left
endpoint is retained because it is compatible with that endpoint. -/

@[expose] public section

private def separated (x y : ℕ) : Prop := x + 1 < y ∨ y + 1 < x

private instance instDecidableSeparated : DecidableRel separated := fun x y => inferInstanceAs
  (Decidable (x + 1 < y ∨ y + 1 < x))

example : [0, 1, 2].pwFilter separated = [0, 2] := by decide

example : ∃ y ∈ [0, 1, 2].pwFilter separated, 1 < y ∧ ¬ separated 1 y := by
  apply List.exists_blocker_of_not_mem_pwFilter (P := (· < ·)) <;> decide
