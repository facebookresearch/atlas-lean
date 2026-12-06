/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsPlusSubOneDefs

namespace MetaMathlibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsPlusSubOne

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : InequivalenceOfSimpleFunctionsPlusSubOneInstance) :
    inequivalenceOfSimpleFunctionsPlusSubOneDec (bitEncode i) = true ↔
      WellFormed i ∧ InequivalenceOfSimpleFunctionsPlusSubOneFeasible i := by
  simp [inequivalenceOfSimpleFunctionsPlusSubOneDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := InequivalenceOfSimpleFunctionsPlusSubOneInstance

/-- `sub1` is `1 - e` truncated at `0`, and token lists are prefix lists. -/
example : (PlusSubOneExpr.sub1 (.var 0)).eval (fun _ => 3) = 0 ∧
    (PlusSubOneExpr.plus (.var 0) (.const 2)).tokens = [(2, 0), (0, 0), (1, 2)] := by decide

/-- The only expression with token list `[(0, 0)]` is `x₀`. -/
private theorem eq_var_zero (f : PlusSubOneExpr) (h : f.tokens = [(0, 0)]) : f = .var 0 := by
  cases f <;> simp_all [PlusSubOneExpr.tokens]

/-- No expression has the empty token list. -/
private theorem tokens_ne_nil (f : PlusSubOneExpr) : f.tokens ≠ [] := by
  cases f <;> simp [PlusSubOneExpr.tokens]

/-- `x₀` and `sub1(x₀)` differ at `x₀ = 0`: accepted. -/
example :
    inequivalenceOfSimpleFunctionsPlusSubOneDec
      (bitEncode ((1, [(0, 0)], [(3, 0), (0, 0)]) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨⟨⟨⟨.var 0, rfl⟩, by decide⟩, ⟨⟨.sub1 (.var 0), rfl⟩, by decide⟩⟩,
    ⟨.var 0, .sub1 (.var 0), rfl, rfl, fun _ => 0, by decide⟩⟩

/-- `x₀` and `x₀` agree everywhere: the well-formed instance is rejected. -/
example : WellFormed ((1, [(0, 0)], [(0, 0)]) : Inst) ∧
    inequivalenceOfSimpleFunctionsPlusSubOneDec
      (bitEncode ((1, [(0, 0)], [(0, 0)]) : Inst)) = false := by
  refine ⟨⟨⟨⟨.var 0, rfl⟩, by decide⟩, ⟨⟨.var 0, rfl⟩, by decide⟩⟩, ?_⟩
  cases h : inequivalenceOfSimpleFunctionsPlusSubOneDec (bitEncode ((1, [(0, 0)], [(0, 0)]) : Inst))
  · rfl
  · obtain ⟨-, f, g, hf, hg, a, ha⟩ := (dec_bitEncode _).1 h
    rw [eq_var_zero f hf, eq_var_zero g hg] at ha
    exact absurd rfl ha

/-- The constant `0` is representable but malformed (constants are positive), although `x₀` and
`0` differ at `x₀ = 1`. -/
example : InequivalenceOfSimpleFunctionsPlusSubOneFeasible ((1, [(0, 0)], [(1, 0)])) ∧
    ¬ WellFormed ((1, [(0, 0)], [(1, 0)]) : Inst) :=
  ⟨⟨.var 0, .const 0, rfl, rfl, fun _ => 1, by decide⟩, fun h => absurd h.2.2 (by decide)⟩

/-- With no variables, `x₀` and `x₁` are still separated, but they are not expressions over
`X`: malformed. -/
example : InequivalenceOfSimpleFunctionsPlusSubOneFeasible ((0, [(0, 0)], [(0, 1)])) ∧
    ¬ WellFormed ((0, [(0, 0)], [(0, 1)]) : Inst) :=
  ⟨⟨.var 0, .var 1, rfl, rfl, fun k => k, by decide⟩, fun h => absurd h.1.2 (by decide)⟩

/-- A token no expression produces makes the list unparsable: malformed and never feasible. -/
example : ¬ InequivalenceOfSimpleFunctionsPlusSubOneFeasible ((1, [(9, 0)], [(0, 0)])) := by
  rintro ⟨f, -, hf, -⟩
  cases f <;> simp [PlusSubOneExpr.tokens] at hf

/-- The empty token list is the token list of no expression, so it is never feasible. -/
example : ¬ InequivalenceOfSimpleFunctionsPlusSubOneFeasible ((1, [], [(0, 0)])) :=
  fun ⟨f, _, hf, _⟩ => tokens_ne_nil f hf

/-- A lone continuation bit is a truncated instance encoding. -/
example : inequivalenceOfSimpleFunctionsPlusSubOneDec [true] = false := by
  have h : bitDecode (α := Inst) [true] = none := rfl
  simp [inequivalenceOfSimpleFunctionsPlusSubOneDec, h]

end MetaMathlibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsPlusSubOne
