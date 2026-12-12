/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.Algol.Procedures

/-! Regression tests for Clarke's execution and proof systems. -/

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
  exact Exec.call rfl rfl rfl (by simp) (by simp) rfl Exec.assign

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
  exact Exec.localVar
    (t := ⟨[(.global 1, 5), (.local 0, 7), (.global 2, 4), (.global 3, 5)], 1⟩) Exec.assign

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
  · change ¬ (4 : ℕ) = 5
    decide
  · refine Exec.seq (t := ⟨[(.global 0, 5), (.global 1, 5)], 0⟩) Exec.assign ?_
    exact Exec.call rfl rfl rfl (by simp) (by simp) rfl (Exec.iteTrue rfl Exec.skip)

/-- An undeclared outer procedure defeats validity even when no execution could terminate. -/
private theorem missingGlobalNotValid :
    ¬ Triple.Valid (7 : ℕ) (⟨⊥, .call 42 [] [], ⊤, noProcs⟩ : Triple L L) := by
  intro h
  have missing := h.1.1 42 (by simp [Stmt.freeProcedures])
  exact Bool.noConfusion missing

/-- A missing association does not make `x := x` diverge or get stuck. -/
private theorem initialRead : Terminates 7 noProcs (.assign 0 (var 0)) [] [(0, 7)] :=
  ⟨⟨[(.global 0, 7)], 0⟩, Exec.assign, rfl⟩

/-- On a one-element domain, another store with the same allocation counter can make the same
execution choices, because all valuations coincide. The final counters still agree. -/
private theorem replaySingleton {E : Language} [E.Structure Unit] {e : Environment E}
    {b : Bindings E} {c : Stmt E} {s t : Store Unit} (run : Exec () e b c s t) :
    ∀ s' : Store Unit, s'.next = s.next → ∃ t', Exec () e b c s' t' ∧ t'.next = t.next := by
  induction run with
  | skip => exact fun s' h => ⟨s', Exec.skip, h⟩
  | seq _ _ ih₁ ih₂ =>
    intro s' hn
    obtain ⟨t', h₁, htn⟩ := ih₁ s' hn
    obtain ⟨r', h₂, hrn⟩ := ih₂ t' htn
    exact ⟨r', Exec.seq h₁ h₂, hrn⟩
  | assign => exact fun _ h => ⟨_, Exec.assign, h⟩
  | @iteTrue b guard _ _ s _ hg _ ih =>
    intro s' hn
    obtain ⟨t', h, htn⟩ := ih s' hn
    have hval : s'.valuation b () = s.valuation b () := Subsingleton.elim _ _
    exact ⟨t', Exec.iteTrue (hval.symm ▸ hg) h, htn⟩
  | @iteFalse b guard _ _ s _ hg _ ih =>
    intro s' hn
    obtain ⟨t', h, htn⟩ := ih s' hn
    have hval : s'.valuation b () = s.valuation b () := Subsingleton.elim _ _
    exact ⟨t', Exec.iteFalse (hval.symm ▸ hg) h, htn⟩
  | @whileFalse b guard _ s hg =>
    intro s' hn
    have hval : s'.valuation b () = s.valuation b () := Subsingleton.elim _ _
    exact ⟨s', Exec.whileFalse (hval.symm ▸ hg), hn⟩
  | @whileTrue b guard _ s _ _ hg _ _ ih₁ ih₂ =>
    intro s' hn
    obtain ⟨t', h₁, htn⟩ := ih₁ s' hn
    obtain ⟨r', h₂, hrn⟩ := ih₂ t' htn
    have hval : s'.valuation b () = s.valuation b () := Subsingleton.elim _ _
    exact ⟨r', Exec.whileTrue (hval.symm ▸ hg) h₁ h₂, hrn⟩
  | @localVar b x body s t _ ih =>
    intro s' hn
    obtain ⟨t', h, htn⟩ := ih ⟨(.local s'.next, ()) :: s'.values, s'.next + 1⟩ (by rw [hn])
    refine ⟨t'.drop (.local s'.next), Exec.localVar ?_, htn⟩
    rw [hn] at h ⊢
    exact h
  | localProc _ ih =>
    intro s' hn
    obtain ⟨t', h, htn⟩ := ih s' hn
    exact ⟨t', Exec.localProc h, htn⟩
  | call hq hv hp hdv hdp ha _ ih =>
    intro s' hn
    obtain ⟨t', h, htn⟩ := ih s' hn
    exact ⟨t', Exec.call hq hv hp hdv hdp ha h, htn⟩

/-- Non-vacuity check for expressibility: on a singleton every liberal weakest precondition is
constant on states and is therefore represented by truth or falsity. -/
private theorem expressiveSingleton {E A : Language} [E.Structure Unit] [A.Structure Unit] :
    Expressive E A () := by
  intro c e Q
  have allStates (s₁ s₂ : State Unit) (h₁ : s₁ ∈ WeakestPrecondition () e c Q) :
      s₂ ∈ WeakestPrecondition () e c Q := by
    rintro t₂ ⟨o₂, run₂, _⟩
    obtain ⟨o₁, run₁, _⟩ := replaySingleton run₂
      ⟨s₁.map (fun (x, d) => (.global x, d)), 0⟩ rfl
    have h := h₁ _ ⟨o₁, run₁, rfl⟩
    unfold Holds at h ⊢
    exact Subsingleton.elim (fun x => (List.lookup x _).getD ())
      (fun x => (List.lookup x t₂).getD ()) ▸ h
  by_cases h : ([] : State Unit) ∈ WeakestPrecondition () e c Q
  · exact ⟨⊤, fun s => ⟨fun _ => allStates [] s h, fun _ => Formula.realize_top.mpr trivial⟩⟩
  · exact ⟨⊥, fun s => ⟨fun hf => hf.elim, fun hs => (h (allStates s [] hs)).elim⟩⟩

private def conclusion : Triple L L := ⟨⊤, .skip, ⊤, noProcs⟩

private def exampleSystem : HoareSystem L L :=
  ⟨fun ps q => ps = [.inr ⊤] ∧ q = .inl conclusion⟩

/-- The syntactic rule can use a formula supplied by the assertion theory. -/
private theorem deriveFromTheory (T : L.Formula ℕ → Prop) (h : T ⊤) :
    exampleSystem.Derives T (.inl conclusion) := by
  refine .inference (premises := [.inr ⊤]) ⟨rfl, rfl⟩ ?_
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact .theory h

/-- Even the exact assertion theory does not itself supply proofs of valid Hoare assertions. -/
private theorem theoryIsNotAHoareAxiom :
    conclusion.Valid (7 : ℕ) ∧
      ¬ (HoareSystem.mk fun _ _ => False).Derives (TrueIn ℕ) (.inl conclusion) := by
  constructor
  · constructor
    · simp [conclusion, Environment.Covers, Stmt.freeProcedures, noProcs]
    · intro _ _ _ _
      exact Formula.realize_top.mpr trivial
  · intro h
    cases h with
    | inference h _ => exact h

private abbrev emptySymbols : Primcodable (Σ _ : ℕ, Empty) :=
  Primcodable.ofEquiv (Fin 0)
    ⟨fun s => s.2.elim, Fin.elim0, fun s => s.2.elim, fun i => i.elim0⟩

private theorem emptyArity : @Computable _ ℕ emptySymbols inferInstance Sigma.fst :=
  @Computable.of_eq _ ℕ emptySymbols inferInstance _ _
    (@Computable.const _ ℕ emptySymbols inferInstance 0) (fun s => s.2.elim)

private local instance : SymbolCoding L := ⟨emptySymbols, emptySymbols, emptyArity, emptyArity⟩

/-- A one-rule calculus is effective under the structurally determined proof-line coding. -/
private theorem exampleSystemEffective : exampleSystem.Effective := by
  let packet : List (ProofLine L L) × ProofLine L L := ([.inr ⊤], .inl conclusion)
  have hc : ComputablePred (fun n : ℕ => n = ProofLine.ruleCode packet) :=
    (Primrec.eq.comp Primrec.id (Primrec.const _)).computablePred
  apply hc.to_re.of_eq
  intro n
  constructor
  · rintro rfl
    exact ⟨packet, ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨ps, q⟩, ⟨rfl, rfl⟩, rfl⟩
    rfl

private def BitLanguage : Language where
  Functions
    | 0 => Bool
    | _ + 1 => Empty
  Relations _ := Empty

@[instance_reducible] private def bitStructure (init : Bool) : BitLanguage.Structure Bool where
  funMap {n} symbol _ :=
    match n with
    | 0 => bif (symbol : Bool) then init else false
    | _ + 1 => symbol.elim
  RelMap symbol _ := symbol.elim

private def initIsZero : BitLanguage.Formula ℕ :=
  (Constants.term (L := BitLanguage) true).equal (Constants.term (L := BitLanguage) false)

/-- The truth of a formula distinguishes the interpretations with different initial values. -/
private theorem initializationIsVisible :
    @TrueIn BitLanguage Bool (bitStructure false) initIsZero ∧
      ¬ @TrueIn BitLanguage Bool (bitStructure true) initIsZero := by
  refine ⟨fun _ => rfl, ?_⟩
  intro h
  exact Bool.noConfusion (h fun _ => false)

#print axioms lexicalVariableScope
#print axioms procedureAndVariableParameters
#print axioms recursiveCall
#print axioms missingGlobalNotValid
#print axioms initialRead
#print axioms replaySingleton
#print axioms expressiveSingleton
#print axioms deriveFromTheory
#print axioms theoryIsNotAHoareAxiom
#print axioms emptyArity
#print axioms exampleSystemEffective
#print axioms initializationIsVisible

end Cslib.Algol.Tests
