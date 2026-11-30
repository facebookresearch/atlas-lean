/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LukasiewiczSatisfiabilityDefs
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.LukasiewiczSatisfiability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : LukasiewiczSatisfiabilityInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : LukasiewiczSatisfiabilityInstance) :
    lukasiewiczSatisfiabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ LukasiewiczSatisfiabilityFeasible i := by
  simp [lukasiewiczSatisfiabilityDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : LukasiewiczSatisfiabilityInstance)
    (h : ¬ WellFormed i) : lukasiewiczSatisfiabilityDec (bitEncode i) = false := by
  simp [lukasiewiczSatisfiabilityDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : lukasiewiczSatisfiabilityDec [true] = false := by
  have h : bitDecode (α := LukasiewiczSatisfiabilityInstance) [true] = none := rfl
  simp [lukasiewiczSatisfiabilityDec, h]

open MVTerm

/-- The binary codes: `1` is `⊕`, `2` is `⊗`, `3` is `→`, `4` is `∧`, `5` is `∨`; other codes name
no connective. -/
example : binary 1 zero one = some (oplus zero one) ∧ binary 2 zero one = some (otimes zero one) ∧
    binary 3 zero one = some (imp zero one) ∧ binary 4 zero one = some (wedge zero one) ∧
      binary 5 zero one = some (vee zero one) ∧ binary 6 zero one = none := by decide

/-- The reader is postfix: `0` negates, `6` and `7` are the constants, `k + 8` is `xₖ`, and a
binary code combines the two topmost terms in order. -/
example : parse [8, 0] [] = some (neg (var 0)) := rfl

example : parse [8, 9, 3] [] = some (imp (var 0) (var 1)) := rfl

example : parse [6, 7, 1] [] = some (oplus zero one) := rfl

/-- A binary code without its operands does not parse. -/
example : parse [1] [] = none := rfl

/-- The standard MV-algebra: `1 ⊕ 1 = 1`, `½ ⊗ ½ = 0`, and `x → x = 1`. -/
example : eval (fun _ => 0) (oplus one one) = 1 := by norm_num [eval]

example : eval (fun _ => 1 / 2) (otimes (var 0) (var 0)) = 0 := by norm_num [eval]

example (σ : ℕ → ℝ) : eval σ (imp (var 0) (var 0)) = 1 := by simp [eval]

/-- The constant `1` has value `1`. -/
example : lukasiewiczSatisfiabilityDec (enc [7]) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, _, rfl, fun _ => 0,
    fun _ => by norm_num, by simp [eval]⟩

/-- The constant `0` never has value `1`. -/
example : ¬ LukasiewiczSatisfiabilityFeasible [6] := by
  rintro ⟨φ, hφ, σ, -, h⟩
  simp only [parse, Option.some.injEq] at hφ
  subst hφ
  norm_num [eval] at h

/-- A binary code without its operands is malformed, so the instance is rejected. -/
example : lukasiewiczSatisfiabilityDec (enc [1]) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.LukasiewiczSatisfiability
