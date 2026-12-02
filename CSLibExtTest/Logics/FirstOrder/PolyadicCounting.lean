/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.PolyadicCounting

open Cslib.Logic.PolyadicCounting

private def predModel (p : ℕ) (x : Fin 3) : Bool := if p = 0 then x < 2 else x = 1
private def topF : Formula := .neg .bot
private def taut (i : ℕ) : Formula := .equal i i

-- The diagonal contains all three equal pairs, including repeated entries. The six off-diagonal
-- pairs outnumber the three singleton tuples, but not conversely.
example : (Formula.ge 2 (.equal 0 1) 1 topF).eval predModel (fun _ ↦ 0) = true := by decide
example : (Formula.ge 2 (.neg (.equal 0 1)) 1 topF).eval predModel (fun _ ↦ 0) = true := by decide
example : (Formula.ge 1 topF 2 (.neg (.equal 0 1))).eval predModel (fun _ ↦ 0) = false := by decide

-- With two bound indices, index 2 still denotes the old free variable. The same quantified
-- expression changes truth when only that outer assignment changes.
private def outer : Formula := .ge 2 (.conj (.pred 0 2) (.equal 0 1)) 1 topF
example : outer.eval predModel (fun _ ↦ 1) = true := by decide
example : outer.eval predModel (fun _ ↦ 2) = false := by decide
example : outer.Scoped 1 ∧ ¬ outer.Scoped 0 := by simp [outer, topF, Formula.Scoped]

-- With one nullary tuple there is one witness to a true formula and none to a false one.
example : tupleCount 3 0 (fun _ ↦ true) = 1 := by decide
example : tupleCount 3 0 (fun _ ↦ false) = 0 := by decide

-- In the source's example, counting P(x)∧Q(x) over (x,y) gives 3*1, whereas counting
-- P(x)∧Q(y) over (x,y) gives 2*1. The reverse comparison is false.
private def same : Formula := .conj (.pred 0 0) (.pred 1 0)
private def split : Formula := .conj (.pred 0 0) (.pred 1 1)
example : (Formula.ge 2 same 2 split).eval predModel (fun _ ↦ 0) = true := by decide
example : (Formula.ge 2 split 2 same).eval predModel (fun _ ↦ 0) = false := by decide

example : (Formula.ex (taut 0)).code ∈ finiteSatCodes := by
  apply (code_mem_finiteSatCodes _).mpr
  exact ⟨0, fun _ _ ↦ false, fun _ ↦ 0, by decide⟩

example : Formula.bot.code ∉ finiteSatCodes := by
  rw [code_mem_finiteSatCodes]
  rintro ⟨_, _, _, h⟩
  cases h
