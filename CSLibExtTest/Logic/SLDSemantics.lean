/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.SLDSemantics

open FirstOrder FirstOrder.Language Cslib.LogicProgramming Cslib.LogicProgramming.SLD

-- A signature without constants or other functions; use two unary predicates.
private def testLang : Language.{0, 0} where
  Functions _ := Empty
  Relations _ := Bool

private def atom (predicate : Bool) (x : ℕ) : Atom testLang :=
  ⟨1, predicate, fun _ => Term.var x⟩

private def program : Set (Clause testLang) :=
  {(atom false 0, []), (atom true 0, [atom false 0])}

private lemma exampleTree : HasImplicationTree (termInstances program) (atom true 1) := by
  let fact : DefiniteClause (Atom testLang) := ⟨atom false 1, []⟩
  let rule : DefiniteClause (Atom testLang) := ⟨atom true 1, [atom false 1]⟩
  have hFact : fact ∈ termInstances program := by
    refine ⟨(atom false 0, []), by simp [program], fun _ => Term.var 1, rfl, rfl⟩
  have hRule : rule ∈ termInstances program := by
    refine ⟨(atom true 0, [atom false 0]), by simp [program], fun _ => Term.var 1, rfl, rfl⟩
  apply HasImplicationTree.node hRule
  intro A hA
  obtain rfl : A = atom false 1 := by simpa [rule] using hA
  exact HasImplicationTree.node hFact (by simp [fact])

-- A fact with a variable can be used at the same instance as the body of another rule.
example : CorrectAnswer.{0, 0, 0} program [atom true 0] (fun _ => Term.var 1) := by
  apply correctAnswer_of_hasImplicationTrees
  intro A hA
  obtain rfl : A = atom true 0 := by simpa using hA
  exact exampleTree

-- The query is not entailed when there is no program clause from which to build a tree.
example : ¬ CorrectAnswer.{0, 0, 0} (∅ : Set (Clause testLang)) [atom true 0] Term.var := by
  intro h
  have tree := CorrectAnswer.hasImplicationTree h (by simp : atom true 0 ∈ [atom true 0])
  have model : IsModel (termInstances (∅ : Set (Clause testLang))) ∅ := by
    rintro c ⟨d, hd, _⟩
    exact hd.elim
  exact (leastModel_characterization _).2.1.2 model
    (hasImplicationTree_iff_mem_leastModel.1 tree)

-- Bindings outside the original query do not affect answer generality.
example : AnswerMoreGeneral [atom true 0] (fun _ => Term.var 0)
    (fun n => if n = 0 then Term.var 0 else Term.var 1) := by
  refine ⟨Term.var, by simp, ?_⟩
  intro v
  have hv : v.val = 0 := by
    simpa [queryVars, Atom.vars, atom] using v.property
  simp [hv]

-- One residual variable cannot be instantiated to two different query variables.
example : ¬ AnswerMoreGeneral [atom true 0, atom true 1] (fun _ => Term.var 0) Term.var := by
  rintro ⟨τ, _, h⟩
  have h₀ := h ⟨0, by simp [queryVars, Atom.vars, atom]⟩
  have h₁ := h ⟨1, by simp [queryVars, Atom.vars, atom]⟩
  change τ 0 = Term.var 0 at h₀
  change τ 0 = Term.var 1 at h₁
  have impossible := Term.var.inj (h₀.symm.trans h₁)
  omega
