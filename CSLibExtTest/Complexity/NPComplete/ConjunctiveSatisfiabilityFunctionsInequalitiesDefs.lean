/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConjunctiveSatisfiabilityFunctionsInequalitiesDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveSatisfiabilityFunctionsInequalities

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : ConjunctiveSatisfiabilityInstance) :
    conjunctiveSatisfiabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ ConjunctiveSatisfiabilityFeasible i := by
  simp [conjunctiveSatisfiabilityDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : ConjunctiveSatisfiabilityInstance)
    (h : ¬ WellFormed i) : conjunctiveSatisfiabilityDec (bitEncode i) = false := by
  simp [conjunctiveSatisfiabilityDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : conjunctiveSatisfiabilityDec [true] = false := by
  have h : bitDecode (α := ConjunctiveSatisfiabilityInstance) [true] = none := rfl
  simp [conjunctiveSatisfiabilityDec, h]

/-- `termValues` evaluates the nodes in order: the variable `x₀ = 10`, the constant `5 - 2`, and
the symbol `f₇` (here read as the sum) of the two earlier nodes. -/
example : termValues (fun _ => 10) (fun _ l => l.sum)
    [(0, (0, 0), []), (1, (5, 2), []), (2, (7, 0), [0, 1])] = [10, 3, 13] := by decide

/-- The literal codes: `0` is `≤`, `1` is `>` (the first side larger), `2` is `=`, and every
code from `3` on is `≠`. -/
example : LiteralHolds [1, 2] (0, 0, 1) := by simp [LiteralHolds]

example : LiteralHolds [2, 1] (1, 0, 1) := by simp [LiteralHolds]

example : LiteralHolds [3, 3] (2, 0, 1) := by simp [LiteralHolds]

example : LiteralHolds [1, 2] (7, 0, 1) := by simp [LiteralHolds]

/-- On equal sides `≤` holds and `>` and `≠` fail, which separates `≤` from `<` and `>` from `≥`. -/
example : LiteralHolds [3, 3] (0, 0, 1) := by simp [LiteralHolds]

example : ¬ LiteralHolds [3, 3] (1, 0, 1) := by simp [LiteralHolds]

example : ¬ LiteralHolds [3, 3] (3, 0, 1) := by simp [LiteralHolds]

/-- `x₀ ≤ 1` holds with `x₀ = 0`. -/
example : conjunctiveSatisfiabilityDec
    (bitEncode (([(0, (0, 0), []), (1, (1, 0), [])], [(0, 0, 1)]) :
      ConjunctiveSatisfiabilityInstance)) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => 0, fun _ _ => 0, by
    simp [LiteralHolds, termValues, nodeValue]⟩

/-- `0 > 1` between two constants fails under every assignment. -/
example : ¬ ConjunctiveSatisfiabilityFeasible
    (([(1, (0, 0), []), (1, (1, 0), [])], [(1, 0, 1)]) : ConjunctiveSatisfiabilityInstance) := by
  rintro ⟨σ, φ, h⟩
  have := h (1, 0, 1) (by simp)
  simp [LiteralHolds, termValues, nodeValue] at this

/-- A node kind `3` is malformed, so the instance is rejected. -/
example : conjunctiveSatisfiabilityDec
    (bitEncode (([(3, (0, 0), []), (1, (1, 0), [])], [(0, 0, 1)]) :
      ConjunctiveSatisfiabilityInstance)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveSatisfiabilityFunctionsInequalities
