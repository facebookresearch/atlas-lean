/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KConstraintSatisfactionDefs

namespace MetaMathlibExt.Complexity.NPComplete.KConstraintSatisfaction

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Minimum3DnfSatisfiability (satisfiedCount)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : KConstraintSatisfactionInstance) : List Bool := bitEncode i

private theorem accepts_encoding (k : ℕ) (i : KConstraintSatisfactionInstance) :
    kConstraintSatisfactionDec k (bitEncode i) = true ↔
      WellFormed k i ∧ KConstraintSatisfactionFeasible i := by
  simp [kConstraintSatisfactionDec, bitDecode_bitEncode]

private theorem rejects_malformed (k : ℕ) (i : KConstraintSatisfactionInstance)
    (h : ¬ WellFormed k i) : kConstraintSatisfactionDec k (bitEncode i) = false := by
  simp [kConstraintSatisfactionDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : kConstraintSatisfactionDec 2 [true] = false := by
  have h : bitDecode (α := KConstraintSatisfactionInstance) [true] = none := rfl
  simp [kConstraintSatisfactionDec, h]

/-- A clause is a conjunction: it counts only when all its literals hold. -/
example : satisfiedCount (fun _ => true) [[(0, true), (1, false)], [(0, true)]] = 1 := by
  decide

/-- With `k = 2`, the clauses `u₀ ∧ ¬u₁` and `¬u₀` leave one clause satisfiable (`K = 1`). -/
example : kConstraintSatisfactionDec 2 (enc (2, [[(0, true), (1, false)], [(0, false)]], 1)) =
    true :=
  (accepts_encoding 2 _).2 ⟨by unfold WellFormed; decide, fun j => j == 0, by decide⟩

/-- The clauses `u₀` and `¬u₀` cannot both be satisfied. -/
example : ¬ KConstraintSatisfactionFeasible (1, [[(0, true)], [(0, false)]], 2) := by
  rintro ⟨σ, h⟩
  unfold satisfiedCount at h
  cases hσ : σ 0 <;> simp [hσ] at h

/-- A clause longer than `k` is malformed, so the instance is rejected. -/
example : kConstraintSatisfactionDec 2 (enc (3, [[(0, true), (1, true), (2, true)]], 1)) = false :=
  rejects_malformed 2 _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.KConstraintSatisfaction
