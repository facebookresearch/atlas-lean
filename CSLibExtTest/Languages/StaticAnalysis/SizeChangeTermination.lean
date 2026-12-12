/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.SizeChangeTermination

/-! Tests separating infinite syntactic flow, successful calls, and strict descent. -/

namespace Cslib.Languages.SizeChange.Tests

open WantedExt.ComputerScience.SizeChangeTermination

-- One unary function calls itself. Its argument is either the same parameter or a
-- nullary primitive that returns an error. The two programs have the same call graph.
private abbrev arg (fails : Bool) : Expr (fun _ : Fin 1 => 1) (fun _ : Unit => 0) 1 :=
  if fails then .primitive () (fun i => i.elim0) else .param 0

private abbrev prog (fails : Bool) : Program ℕ Unit 0 where
  arity _ := 1
  opArity _ := 0
  primitive _ _ := none
  test _ := some true
  body _ := .call 0 0 (fun _ => arg fails)

private def site (fails : Bool) : Call (prog fails) :=
  ⟨0, 0, 0, fun _ => arg fails, .here⟩

private abbrev logic (b : Bool) :=
  size_change_termination_definitions (prog b) (· < ·) (fun _ _ _ => Nat.lt_trans) Nat.lt_wfRel.wf

private abbrev graphs (b : Bool) (mark : Change) (c : Call (prog b)) :
    Graph (prog b) c.caller c.callee := ⟨fun _ _ => some mark⟩

private theorem loopFlow (b) : (fun _ => site b) ∈ (logic b).flowOmega := by
  rw [(logic b).flowOmega_spec, (logic b).flow_infinite]; exact ⟨rfl, fun _ => rfl⟩

-- In the identity call, constant arguments genuinely realize an infinite call flow. Weak
-- edges cannot certify termination simply because there is a thread at every step.
example : Realizes (fun _ => site false) (fun _ _ => 7) ∧
    (fun _ => site false) ∉ (logic false).descOmega (graphs false .weak) := by
  refine ⟨fun _ _ => .param _ _, ?_⟩
  intro h
  obtain ⟨_, start, ps, _, inf⟩ := ((logic false).descOmega_spec _ _).mp h
  apply inf
  apply Set.Finite.subset Set.finite_empty
  rintro n ⟨G, hG, edge⟩
  rw [(logic false).multipath_spec] at hG
  change some (⟨_, _, graphs false .weak (site false)⟩ : AnyGraph _) = some G at hG
  obtain rfl := Option.some.inj hG
  obtain ⟨_, _, _, _, impossible⟩ := edge
  cases impossible

-- Conversely the erroring argument permits a strict graph: the safety implication has
-- no successful argument evaluation to check at the actual call. Syntactic flow is not
-- a witness of an execution, even at its first step.
example : (fun _ => site true) ∈ (logic true).flowOmega ∧
    (logic true).safe (site true) (graphs true .strict (site true)) ∧
    ∀ values, ¬ Realizes (fun _ => site true) values := by
  have err (env : Fin 1 → ℕ) (x : ℕ) : ¬ Evaluates (prog true) env (arg true) x := by
    intro ev
    change Evaluates (prog true) env (.primitive () (fun i => i.elim0)) x at ev
    cases ev with | primitive _ _ _ _ impossible => cases impossible
  refine ⟨loopFlow _, ((logic true).safe_spec _ _).mpr ?_, ?_⟩
  · intro env i j x ev; exact (err env x ev).elim
  · intro values run; exact err _ _ (run 0 0)

-- The promoted specification includes the empty finite flow but not the empty thread.
example : Word.finite [] ∈ (logic false).flow ∧
    ¬ (logic false).thread (.finite []) 0 (.finite []) := by
  constructor
  · rw [(logic false).flow_finite]; exact ⟨0, rfl, .nil, by simp⟩
  · intro th
    obtain ⟨p, impossible⟩ := (((logic false).thread_spec _ _ _).mp th).1
    cases impossible

-- Along the identity loop the only parameter is a weak self-edge. The semantic theorem
-- applies to *any* realization and *any* starting offset, not just the constant example.
private theorem safeAtIdentity (c : Call (prog false)) :
    (logic false).safe c (graphs false .weak c) := by
  rw [(logic false).safe_spec]
  obtain ⟨caller, callee, lbl, args, contained⟩ := c
  change ContainsCall lbl callee args (.call 0 0 (fun _ => arg false)) at contained
  cases contained with
  | here =>
    intro env i j x ev
    change Evaluates (prog false) env (.param 0) x at ev
    cases ev
    constructor
    · intro e; cases e
    · intro _; exact ((logic false).weak_spec _ _).mpr
        (Or.inr (congrArg env (Subsingleton.elim _ _)))
  | argument _ _ _ _ inner =>
    change ContainsCall _ _ _ (.param 0) at inner
    cases inner

example (start : ℕ) (vals : ℕ → Parameter (prog false) → ℕ)
    (run : Realizes (fun _ => site false) vals) :
    ∃ t, ∀ j ≥ t, vals (start + j) ⟨0, 0⟩ = vals (start + t) ⟨0, 0⟩ := by
  let D := logic false
  let gs := graphs false .weak
  let cs := fun _ : ℕ => site false
  let ps := fun _ : ℕ => (⟨0, 0⟩ : Parameter (prog false))
  have path : D.thread (D.multipath gs (.infinite cs)) start (.infinite ps) := by
    rw [D.thread_spec, D.multipath_spec]
    refine ⟨⟨_, rfl⟩, ?_, ?_⟩
    · rintro n p hp; obtain rfl := Option.some.inj hp; exact Or.inl ⟨_, rfl, rfl⟩
    · rintro n p q hp hq; obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hq
      exact ⟨_, .weak, rfl, 0, 0, rfl, rfl, rfl⟩
  exact (thread_eventually_constant D (fun _ _ _ => Nat.lt_trans) Nat.lt_wfRel.wf
    gs safeAtIdentity cs vals run start ps path).1

-- For the erroring self-call every syntactic infinite flow really does have a strict
-- thread. Apply the general soundness direction to its constant flow, without treating
-- an error as successful evaluation or claiming that this program returns a natural.
private theorem safeAtError (c : Call (prog true)) :
    (logic true).safe c (graphs true .strict c) := by
  rw [(logic true).safe_spec]
  obtain ⟨caller, callee, lbl, args, contained⟩ := c
  change ContainsCall lbl callee args (.call 0 0 (fun _ => arg true)) at contained
  cases contained with
  | here =>
    intro env i j x ev
    change Evaluates (prog true) env (.primitive () (fun i => i.elim0)) x at ev
    cases ev with | primitive _ _ _ _ impossible => cases impossible
  | argument _ _ _ _ inner =>
    change ContainsCall _ _ _ (.primitive () (fun i => i.elim0)) at inner
    cases inner with | primitive _ _ i _ => exact i.elim0

private theorem certified :
    (logic true).sizeChangeTerminating (graphs true .strict) safeAtError := by
  let D := logic true
  let gs := graphs true .strict
  rw [D.sizeChangeTerminating_spec]
  ext cs
  rw [D.descOmega_spec]; refine ⟨fun flow => ⟨flow, ?_⟩, And.left⟩
  let ps (n : ℕ) : Parameter (prog true) := ⟨(cs n).caller, 0⟩
  let G (n : ℕ) : AnyGraph (prog true) := ⟨(cs n).caller, (cs n).callee, gs (cs n)⟩
  have atG (n) : (D.multipath gs (.infinite cs)).get? (0 + n) = some (G n) := by
    rw [D.multipath_spec]; exact congrArg (fun t => some (G t)) (Nat.zero_add n)
  have edge (n) : HasEdge (G n) (ps n) (ps (n + 1)) .strict := by
    refine ⟨0, 0, rfl, ?_, rfl⟩
    exact congrArg (fun f : Fin 1 => (⟨f, 0⟩ : Parameter (prog true))) (Subsingleton.elim _ _)
  refine ⟨0, ps, (D.thread_spec _ _ _).mpr ⟨⟨_, rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro n p hp; obtain rfl := Option.some.inj hp; exact Or.inl ⟨_, atG n, rfl⟩
  · rintro n p q hp hq; obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hq
    exact ⟨_, .strict, atG n, edge n⟩
  · apply Set.infinite_univ.mono
    exact fun n _ => ⟨_, atG n, edge n⟩

example (values : ℕ → Parameter (prog true) → ℕ) : ¬ Realizes (fun _ => site true) values :=
  not_realizes_of_sizeChangeTerminating (logic true) (fun _ _ _ => Nat.lt_trans) Nat.lt_wfRel.wf
    (graphs true .strict) safeAtError certified _ (loopFlow _) values

end Cslib.Languages.SizeChange.Tests
