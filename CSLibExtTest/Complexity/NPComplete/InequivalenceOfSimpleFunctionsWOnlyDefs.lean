/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsWOnlyDefs

namespace MetaMathlibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsWOnly

open MetaMathlibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctions (SimpleExpr)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : InequivalenceOfSimpleFunctionsWOnlyInstance) :
    inequivalenceOfSimpleFunctionsWOnlyDec (bitEncode i) = true ↔
      WellFormed i ∧ InequivalenceOfSimpleFunctionsWOnlyFeasible i := by
  simp [inequivalenceOfSimpleFunctionsWOnlyDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := InequivalenceOfSimpleFunctionsWOnlyInstance

/-- `tokens` of a variable. -/
private theorem tokens_var (k : ℕ) : (SimpleExpr.var k).tokens = [(0, k, 0)] := by
  unfold SimpleExpr.tokens; rw [WellFounded.fix_eq]

/-- `tokens` of `s`. -/
private theorem tokens_succ (e : SimpleExpr) :
    (SimpleExpr.succ e).tokens = (1, 0, 0) :: e.tokens := by
  unfold SimpleExpr.tokens; rw [WellFounded.fix_eq]

/-- `tokens` of `w`. -/
private theorem tokens_w (e e' : SimpleExpr) :
    (SimpleExpr.w e e').tokens = (6, 0, 0) :: (e.tokens ++ e'.tokens) := by
  unfold SimpleExpr.tokens; rw [WellFounded.fix_eq]

/-- `eval` of a variable. -/
private theorem eval_var (a : ℕ → ℕ) (k : ℕ) : (SimpleExpr.var k).eval a = a k := by
  unfold SimpleExpr.eval; rw [WellFounded.fix_eq]

/-- `eval` of `s`. -/
private theorem eval_succ (a : ℕ → ℕ) (e : SimpleExpr) :
    (SimpleExpr.succ e).eval a = e.eval a + 1 := by
  unfold SimpleExpr.eval; rw [WellFounded.fix_eq]

/-- `eval` of `w`. -/
private theorem eval_w (a : ℕ → ℕ) (e e' : SimpleExpr) :
    (SimpleExpr.w e e').eval a = if e'.eval a = 0 then e.eval a else 0 := by
  unfold SimpleExpr.eval; rw [WellFounded.fix_eq]
  simp

/-- The only expression with token list `[(0, 0, 0)]` is `x₀`. -/
private theorem eq_var_zero (f : SimpleExpr) (h : f.tokens = [(0, 0, 0)]) : f = .var 0 := by
  cases f <;> unfold SimpleExpr.tokens at h <;> rw [WellFounded.fix_eq] at h <;> simp_all

/-- `x₀` and `w(x₀, x₁)` differ when both are `1`: accepted. -/
example : inequivalenceOfSimpleFunctionsWOnlyDec
    (bitEncode ((2, [(0, 0, 0)], [(6, 0, 0), (0, 0, 0), (0, 1, 0)]) :
      InequivalenceOfSimpleFunctionsWOnlyInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨⟨⟨⟨.var 0, tokens_var 0⟩, by decide⟩,
      ⟨⟨.w (.var 0) (.var 1),
        by rw [tokens_w, tokens_var, tokens_var]; rfl⟩, by decide⟩⟩, by decide⟩,
    ⟨.var 0, .w (.var 0) (.var 1), tokens_var 0,
      by rw [tokens_w, tokens_var, tokens_var]; rfl, fun _ => 1,
      by rw [eval_w, eval_var, eval_var]; decide⟩⟩

/-- `x₀` and `x₀` agree everywhere: the well-formed instance is rejected. -/
example : WellFormed ((1, [(0, 0, 0)], [(0, 0, 0)]) : Inst) ∧
    inequivalenceOfSimpleFunctionsWOnlyDec
      (bitEncode ((1, [(0, 0, 0)], [(0, 0, 0)]) : Inst)) = false := by
  refine ⟨⟨⟨⟨⟨.var 0, tokens_var 0⟩, by decide⟩, ⟨⟨.var 0, tokens_var 0⟩, by decide⟩⟩, by decide⟩,
    ?_⟩
  cases h : inequivalenceOfSimpleFunctionsWOnlyDec
    (bitEncode ((1, [(0, 0, 0)], [(0, 0, 0)]) : Inst))
  · rfl
  · obtain ⟨-, f, g, hf, hg, a, ha⟩ := (dec_bitEncode _).1 h
    rw [eq_var_zero f hf, eq_var_zero g hg] at ha
    exact absurd rfl ha

/-- The parent accepts `x₀` against `s(x₀)`, but `s` is not `w`: malformed. -/
example : InequivalenceOfSimpleFunctions.WellFormed
      ((1, [(0, 0, 0)], [(1, 0, 0), (0, 0, 0)]) : InequivalenceOfSimpleFunctionsWOnlyInstance) ∧
    InequivalenceOfSimpleFunctionsWOnlyFeasible ((1, [(0, 0, 0)], [(1, 0, 0), (0, 0, 0)])) ∧
    ¬ WellFormed ((1, [(0, 0, 0)], [(1, 0, 0), (0, 0, 0)]) :
      InequivalenceOfSimpleFunctionsWOnlyInstance) :=
  ⟨⟨⟨⟨.var 0, tokens_var 0⟩, by decide⟩, ⟨⟨.succ (.var 0), by rw [tokens_succ, tokens_var]⟩,
      by decide⟩⟩,
    ⟨.var 0, .succ (.var 0), tokens_var 0, by rw [tokens_succ, tokens_var], fun _ => 0,
      by rw [eval_succ, eval_var]; decide⟩,
    fun h => absurd h.2 (by decide)⟩

/-- With no variables, `x₀` and `x₁` are still separated, but they are not expressions over
`X`: malformed. -/
example : InequivalenceOfSimpleFunctionsWOnlyFeasible ((0, [(0, 0, 0)], [(0, 1, 0)])) ∧
    ¬ WellFormed ((0, [(0, 0, 0)], [(0, 1, 0)]) : InequivalenceOfSimpleFunctionsWOnlyInstance) :=
  ⟨⟨.var 0, .var 1, tokens_var 0, tokens_var 1, fun k => k, by rw [eval_var, eval_var]; decide⟩,
    fun h => absurd h.1.1.2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : inequivalenceOfSimpleFunctionsWOnlyDec [true] = false := by
  have h : bitDecode (α := InequivalenceOfSimpleFunctionsWOnlyInstance) [true] = none := rfl
  simp [inequivalenceOfSimpleFunctionsWOnlyDec, h]

end MetaMathlibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsWOnly
