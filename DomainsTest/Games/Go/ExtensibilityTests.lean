/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Certificate
public import Domains.Games.Go.Protocol

@[expose] public section

/-! Consumers of arbitrary result types, nondeterministic steps, nonalternating
ownership, infinite-result rules and the concrete Go agreement adapter. -/
namespace Go.ExtensibilityTests

/-- Both outcomes of the single chosen action must be covered. -/
private abbrev branchSpec : GameSpec where
  State := Nat
  Action := Unit
  Result := Nat × Nat
  controller _ := .player .black
  Step s _ t := s = 0 ∧ (t = 1 ∨ t = 2)
  Terminal s := 0 < s
  ResultAt s o := 0 < s ∧ o = (s, 0)
  terminal_no_step := by intro s m t terminal step; omega
  result_terminal := fun h => h.1

private def branchCertificate : branchSpec.Certificate .black (fun o => o.2 = 0) 0 1 :=
  .choose rfl () ⟨1, by simp⟩ fun t step =>
    .stop (by rcases step.2 with h | h <;> omega)
      ⟨(t, 0), by
        constructor
        · rcases step.2 with h | h <;> omega
        · rfl⟩
      (by intro o h; rw [h.2])

example {moves final} (trace : branchSpec.Follows .black (fun o => o.2 = 0)
    branchCertificate moves final) : moves.length ≤ 1 :=
  (GameSpec.Follows.sound _ _ _ trace).2.1

example {moves final} (trace : branchSpec.Follows .black (fun o => o.2 = 0)
    branchCertificate moves final) : ∀ o, branchSpec.ResultAt final o → o.2 = 0 :=
  (GameSpec.Follows.sound _ _ _ trace).2.2.2

example : ∃ moves final, branchSpec.Follows .black (fun o => o.2 = 0)
    branchCertificate moves final := GameSpec.Certificate.has_realization _ _ _ branchCertificate

/-- Choosing the action cannot discard its second, unfavorable outcome. -/
example (n : Nat) : ¬ Nonempty (branchSpec.Certificate .black (fun o => o.1 = 1) 0 n) := by
  rintro ⟨cert⟩
  cases cert with
  | stop terminal hasResult good => change 0 < 0 at terminal; omega
  | choose owner action enabled next =>
      have child := next 2 (by exact ⟨rfl, Or.inr rfl⟩)
      have allGood := (GameSpec.Certificate.at_terminal _ _ _ child (by decide)).2
      have impossible := allGood (2, 0) (by exact ⟨by decide, rfl⟩)
      change 2 = 1 at impossible
      omega
  | respond owner enabled next => exact owner rfl

/-- Infinite play is permitted and has an explicitly chosen outcome convention. -/
private abbrev infiniteSpec : GameSpec where
  State := Nat
  Action := Unit
  Result := Nat
  controller _ := .environment
  Step s _ t := t = s + 2
  Terminal _ := False
  ResultAt _ _ := False
  InfiniteResultAt e o := o = e.state 0
  terminal_no_step := fun h => False.elim h
  result_terminal := fun h => False.elim h

private def infiniteRun : infiniteSpec.InfiniteExecution :=
  { state := fun n => 2 * n + 1, action := fun _ => (), legal := by
      intro n
      change 2 * (n + 1) + 1 = (2 * n + 1) + 2
      omega }

example : infiniteSpec.InfiniteResultAt infiniteRun 1 := rfl
example (n : Nat) : infiniteRun.state n % 2 = 1 :=
  GameSpec.InfiniteExecution.invariant infiniteSpec infiniteRun (fun n => n % 2 = 1)
    (by decide) (by
      intro s m t hs step
      change s % 2 = 1 at hs
      change t = s + 2 at step
      simp [step, hs]) n

-- An unchanged next stone player and a separate, alternating settlement player.
private def settlementState : ProtocolState 1 1 :=
  { core := { State.initial with phase := .agreement }, negotiator := .black }
private def afterProposal := settlementState.apply? (Rules.chineseAgreement) (.propose {})
example : afterProposal.map (·.controller) = some (.player .white) := by decide
example : afterProposal.map (fun s => s.core.toMove) = some .black := by decide
example : (afterProposal.bind (fun s => s.apply? (Rules.chineseAgreement) .accept)).map
    (fun s => s.core.phase) = some (.finished (.scored 0)) := by decide
example : (afterProposal.bind (fun s => s.apply? (Rules.chineseAgreement) .resume)).map
    (fun s => s.core.toMove) = some .black := by decide

#print axioms GameSpec.Path.invariant
#print axioms GameSpec.InfiniteExecution.invariant
#print axioms GameSpec.Follows.sound
#print axioms GameSpec.Certificate.has_realization
#print axioms GameSpec.Certificate.at_terminal
#print axioms ProtocolState.finished_rejects_actions
end Go.ExtensibilityTests
