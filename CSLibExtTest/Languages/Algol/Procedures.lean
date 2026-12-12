/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.Algol.Procedures

/-! Regression tests for the static scope and parameter rules of Clarke's language. -/

open Cslib.Algol FirstOrder FirstOrder.Language

namespace Cslib.Algol.Tests

private abbrev L : Language := Language.empty

private local instance : L.Structure ℕ := Language.emptyStructure

private def noProcs : Environment L := ⟨[], by simp⟩

private def var (x : ℕ) : L.Term ℕ := .var x

/-- Calling an outer declaration under a shadowing variable still reads the outer variable.
The temporary variable is removed from the final state. -/
private theorem lexicalVariableScope :
    Terminates 7 noProcs
      (.localProc 0 [] [] (.assign 1 (var 0)) (.localVar 0 (.call 0 [] [])))
      [(0, 4), (1, 99)] [(1, 4), (0, 4)] := by
  refine ⟨⟨[(.global 1, 4), (.global 0, 4)], 1⟩, ?_, rfl⟩
  apply Exec.localProc
  refine Exec.localVar (t := ⟨[(.global 1, 4), (.local 0, 7), (.global 0, 4)], 1⟩) ?_
  refine Exec.call rfl rfl rfl (by simp) (by simp) rfl ?_
  apply Exec.assign
  simp only [Store.Readable, var, Term.varFinset, Finset.mem_singleton]
  rintro _ rfl
  rfl

/-- A procedure actual is looked up at the call site; its variable formal aliases the original
location even when the actual's body declares a local variable of the same name. -/
private theorem procedureAndVariableParameters :
    Terminates 7 noProcs
      (.localProc 0 [0] [] (.assign 0 (var 2))
        (.localProc 1 [5] [9] (.call 9 [5] [])
          (.localProc 0 [0] [] (.localVar 1 (.assign 0 (var 3))) (.call 1 [1] [0]))))
      [(1, 99), (2, 4), (3, 5)] [(1, 5), (2, 4), (3, 5)] := by
  refine ⟨⟨[(.global 1, 5), (.global 2, 4), (.global 3, 5)], 1⟩, ?_, rfl⟩
  apply Exec.localProc
  apply Exec.localProc
  apply Exec.localProc
  refine Exec.call rfl rfl rfl (by simp) (by simp) rfl ?_
  refine Exec.call rfl rfl rfl (by simp) (by simp) rfl ?_
  refine Exec.localVar
    (t := ⟨[(.global 1, 5), (.local 0, 7), (.global 2, 4), (.global 3, 5)], 1⟩) ?_
  apply Exec.assign
  simp only [Store.Readable, var, Term.varFinset, Finset.mem_singleton]
  rintro _ rfl
  rfl

private def eqGuard (x y : ℕ) : Guard L :=
  ⟨(.var (.inl x) : L.Term (ℕ ⊕ Fin 0)).bdEqual (.var (.inl y)),
    (.equal _ _ : BoundedFormula.IsAtomic _).isQF⟩

/-- A recursive call uses the same declaration; the second invocation sees the updated state. -/
private theorem recursiveCall :
    Terminates 7 noProcs
      (.localProc 0 [] [] (.ite (eqGuard 0 1) .skip (.seq (.assign 0 (var 1)) (.call 0 [] [])))
        (.call 0 [] [])) [(0, 4), (1, 5)] [(0, 5), (1, 5)] := by
  refine ⟨⟨[(.global 0, 5), (.global 1, 5)], 0⟩, ?_, rfl⟩
  apply Exec.localProc
  refine Exec.call rfl rfl rfl (by simp) (by simp) rfl ?_
  apply Exec.iteFalse
  · simp only [Store.Readable, eqGuard, Term.bdEqual, BoundedFormula.freeVarFinset,
      Term.varFinsetLeft, Finset.mem_union, Finset.mem_singleton]
    rintro _ (rfl | rfl) <;> rfl
  · change ¬ (4 : ℕ) = 5
    decide
  · refine Exec.seq (t := ⟨[(.global 0, 5), (.global 1, 5)], 0⟩) ?_ ?_
    · apply Exec.assign
      simp only [Store.Readable, var, Term.varFinset, Finset.mem_singleton]
      rintro _ rfl
      rfl
    · refine Exec.call rfl rfl rfl (by simp) (by simp) rfl ?_
      apply Exec.iteTrue
      · simp only [Store.Readable, eqGuard, Term.bdEqual, BoundedFormula.freeVarFinset,
          Term.varFinsetLeft, Finset.mem_union, Finset.mem_singleton]
        rintro _ (rfl | rfl) <;> rfl
      · rfl
      · exact Exec.skip

/-- An undeclared outer procedure defeats validity even when no execution could terminate. -/
private theorem missingGlobalNotValid :
    ¬ Triple.Valid (7 : ℕ) (⟨⊥, .call 42 [] [], ⊤, noProcs⟩ : Triple L L) := by
  intro h
  have missing := h.1.1 42 (by simp [Stmt.freeProcedures])
  exact Bool.noConfusion missing

#print axioms lexicalVariableScope
#print axioms procedureAndVariableParameters
#print axioms recursiveCall
#print axioms missingGlobalNotValid

end Cslib.Algol.Tests
