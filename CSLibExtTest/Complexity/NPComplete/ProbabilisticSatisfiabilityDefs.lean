/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ProbabilisticSatisfiabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.ProbabilisticSatisfiability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Logic.LegacyPL

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : ProbabilisticSatisfiabilityInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : ProbabilisticSatisfiabilityInstance) :
    probabilisticSatisfiabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ ProbabilisticSatisfiabilityFeasible i := by
  simp [probabilisticSatisfiabilityDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : ProbabilisticSatisfiabilityInstance)
    (h : ¬ WellFormed i) : probabilisticSatisfiabilityDec (bitEncode i) = false := by
  simp [probabilisticSatisfiabilityDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : probabilisticSatisfiabilityDec [true] = false := by
  have h : bitDecode (α := ProbabilisticSatisfiabilityInstance) [true] = none := rfl
  simp [probabilisticSatisfiabilityDec, h]

/-- An assignment to `0, …, n - 1` reads `false` beyond `n`. -/
example : extend (fun _ : Fin 1 => true) 0 = true ∧ extend (fun _ : Fin 1 => true) 5 = false :=
  ⟨rfl, rfl⟩

/-- The empty clause, which no assignment satisfies, with probability `0`: the point mass on
the only assignment to no variables gives it probability `0`. -/
example : probabilisticSatisfiabilityDec (enc (0, [([], (0, 1))])) = true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => 1, fun _ => zero_le_one,
    by simp, ?_⟩
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  simp [prob, CNFClause.Satisfies]

/-- The empty clause cannot have probability `1`. -/
example : ¬ ProbabilisticSatisfiabilityFeasible (0, [([], (1, 1))]) := by
  rintro ⟨π, -, -, h⟩
  have := h _ (List.mem_singleton_self _)
  simp [prob, CNFClause.Satisfies] at this

/-- A probability above `1` is malformed, so the instance is rejected. -/
example : probabilisticSatisfiabilityDec (enc (1, [([(0, true)], (2, 1))])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.ProbabilisticSatisfiability
