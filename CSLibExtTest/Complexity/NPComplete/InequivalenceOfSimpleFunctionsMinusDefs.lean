/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsMinusDefs

namespace MetaMathlibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsMinus

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : InequivalenceOfSimpleFunctionsMinusInstance) :
    inequivalenceOfSimpleFunctionsMinusDec (bitEncode i) = true ↔
      WellFormed i ∧ InequivalenceOfSimpleFunctionsMinusFeasible i := by
  simp [inequivalenceOfSimpleFunctionsMinusDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := InequivalenceOfSimpleFunctionsMinusInstance

/-- `minus` truncates at `0`, and token lists are prefix lists. -/
example : (MinusExpr.minus (.var 0) (.const 3)).eval (fun _ => 1) = 0 ∧
    (MinusExpr.minus (.var 0) (.const 3)).tokens = [(2, 0), (0, 0), (1, 3)] := by decide

/-- The only expression with token list `[(0, 0)]` is `x₀`. -/
private theorem eq_var_zero (f : MinusExpr) (h : f.tokens = [(0, 0)]) : f = .var 0 := by
  cases f <;> simp_all [MinusExpr.tokens]

/-- No expression has the empty token list. -/
private theorem tokens_ne_nil (f : MinusExpr) : f.tokens ≠ [] := by
  cases f <;> simp [MinusExpr.tokens]

/-- `x₀` and the constant `1` differ at `x₀ = 0`: accepted. -/
example :
    inequivalenceOfSimpleFunctionsMinusDec (bitEncode ((1, [(0, 0)], [(1, 1)]) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨⟨⟨⟨.var 0, rfl⟩, by decide⟩, ⟨⟨.const 1, rfl⟩, by decide⟩⟩,
    ⟨.var 0, .const 1, rfl, rfl, fun _ => 0, by decide⟩⟩

/-- `x₀` and `x₀` agree everywhere: the well-formed instance is rejected. -/
example : WellFormed ((1, [(0, 0)], [(0, 0)]) : Inst) ∧
    inequivalenceOfSimpleFunctionsMinusDec
      (bitEncode ((1, [(0, 0)], [(0, 0)]) : Inst)) = false := by
  refine ⟨⟨⟨⟨.var 0, rfl⟩, by decide⟩, ⟨⟨.var 0, rfl⟩, by decide⟩⟩, ?_⟩
  cases h : inequivalenceOfSimpleFunctionsMinusDec (bitEncode ((1, [(0, 0)], [(0, 0)]) : Inst))
  · rfl
  · obtain ⟨-, f, g, hf, hg, a, ha⟩ := (dec_bitEncode _).1 h
    rw [eq_var_zero f hf, eq_var_zero g hg] at ha
    exact absurd rfl ha

/-- The constant `0` is representable but malformed (constants are positive), although `x₀` and
`0` differ at `x₀ = 1`. -/
example : InequivalenceOfSimpleFunctionsMinusFeasible ((1, [(0, 0)], [(1, 0)])) ∧
    ¬ WellFormed ((1, [(0, 0)], [(1, 0)]) : Inst) :=
  ⟨⟨.var 0, .const 0, rfl, rfl, fun _ => 1, by decide⟩, fun h => absurd h.2.2 (by decide)⟩

/-- With no variables, `x₀` and `x₁` are still separated, but they are not expressions over
`X`: malformed. -/
example : InequivalenceOfSimpleFunctionsMinusFeasible ((0, [(0, 0)], [(0, 1)])) ∧
    ¬ WellFormed ((0, [(0, 0)], [(0, 1)]) : Inst) :=
  ⟨⟨.var 0, .var 1, rfl, rfl, fun k => k, by decide⟩, fun h => absurd h.1.2 (by decide)⟩

/-- A token no expression produces makes the list unparsable: malformed and never feasible. -/
example : ¬ InequivalenceOfSimpleFunctionsMinusFeasible ((1, [(9, 0)], [(0, 0)])) := by
  rintro ⟨f, -, hf, -⟩
  cases f <;> simp [MinusExpr.tokens] at hf

/-- The empty token list is the token list of no expression, so it is never feasible. -/
example : ¬ InequivalenceOfSimpleFunctionsMinusFeasible ((1, [], [(0, 0)])) :=
  fun ⟨f, _, hf, _⟩ => tokens_ne_nil f hf

/-- A lone continuation bit is a truncated instance encoding. -/
example : inequivalenceOfSimpleFunctionsMinusDec [true] = false := by
  have h : bitDecode (α := Inst) [true] = none := rfl
  simp [inequivalenceOfSimpleFunctionsMinusDec, h]

end MetaMathlibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsMinus
