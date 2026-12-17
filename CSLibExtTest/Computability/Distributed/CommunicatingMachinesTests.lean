/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.CommunicatingMachines

/-!
# Tests for synchronizability of communicating machines

* A ping system of two peers: peer `0` sends one message to peer `1`, which receives it. Its
  traces are the empty sequence, `!p` and `!p ?p`, and it is synchronizable, hence language
  synchronizable.
* A crossing system of two peers that each send a message to the other before receiving one. The
  send `!a` alone is a `1`-bounded trace, but no synchronous trace sends `a`, so the system is
  neither language synchronizable nor synchronizable.
-/

@[expose] public section

namespace Cslib.Distributed.CommunicatingMachines.Tests

open Cslib

/-! ### A synchronizable ping system -/

/-- One message, from peer `0` to peer `1`. -/
def pingMsgs : MessageSet Unit 2 where
  src _ := 0
  dst _ := 1
  src_ne_dst _ := by decide

/-- Each peer moves once, from `false` to `true`: peer `0` by sending, peer `1` by receiving. -/
def pingSys : System.{0, 0} pingMsgs where
  State _ := Bool
  init _ := false
  machine _ := ⟨fun s _ s' => s = false ∧ s' = true⟩

/-- Every run of the ping system from its initial configuration is labelled `ε`, `!p ?p`, or `!p`
with a non-empty channel at its end. -/
theorem ping_run {τ : List (Action Unit)} {γ : pingSys.Config}
    (h : pingSys.lts.MTr pingSys.initConfig τ γ) :
    τ = [] ∨ (τ = [.send ()] ∧ ¬ γ.IsStable) ∨ τ = [.send (), .recv ()] := by
  cases h with
  | refl => exact Or.inl rfl
  | stepL h₁ h₂ =>
    cases h₁ with
    | send a q hq =>
      cases h₂ with
      | refl =>
        refine Or.inr (Or.inl ⟨rfl, fun hst => ?_⟩)
        have := hst 0 1 (by decide)
        simp [pingMsgs, System.initConfig] at this
      | stepL h₃ h₄ =>
        cases h₃ with
        | send b q' hq' =>
          simp [pingSys, pingMsgs, System.initConfig] at hq hq'
          simp_all
        | recv b q' w hq' hw =>
          cases h₄ with
          | refl => exact Or.inr (Or.inr rfl)
          | stepL h₅ h₆ =>
            cases h₅ with
            | send c q'' hq'' =>
              simp [pingSys, pingMsgs, System.initConfig] at hq hq' hq''
              simp_all
            | recv c q'' w' hq'' hw' =>
              simp [pingSys, pingMsgs, System.initConfig] at hq hq' hq''
              simp_all
    | recv a q w hq hw =>
      simp [pingMsgs, System.initConfig] at hw

/-- The run `!p ?p` of the ping system. -/
theorem ping_isTrace_send_recv : pingSys.IsTrace [.send (), .recv ()] := by
  refine ⟨_, .stepL (System.Step.send _ () true ⟨rfl, rfl⟩)
    (.stepL (System.Step.recv _ () true [] ?_ ?_) .refl)⟩
  · simp [pingSys, pingMsgs, System.initConfig]
  · simp [pingMsgs, System.initConfig]

theorem ping_synchronizable : pingSys.Synchronizable := by
  refine Set.Subset.antisymm
    (pingSys.observations_mono (pingSys.boundedTraces_subset_traces 0)) ?_
  have h₀ : ([] : List (Action Unit)) ∈ pingSys.boundedTraces 0 := ⟨⟨_, .refl⟩, [], rfl⟩
  have h₂ : [.send (), .recv ()] ∈ pingSys.boundedTraces 0 := ⟨ping_isTrace_send_recv, [()], rfl⟩
  rintro o (⟨w, ⟨τ, hτ, rfl⟩, rfl⟩ | ⟨τ, hτ, γ, hγ, hst, rfl⟩)
  · obtain ⟨γ, hγ⟩ := pingSys.mem_traces_iff.1 hτ
    rcases ping_run hγ with rfl | ⟨rfl, -⟩ | rfl
    · exact Or.inl ⟨_, ⟨[], h₀, rfl⟩, rfl⟩
    · exact Or.inl ⟨_, ⟨_, h₂, rfl⟩, rfl⟩
    · exact Or.inl ⟨_, ⟨_, h₂, rfl⟩, rfl⟩
  · rcases ping_run hγ with rfl | ⟨rfl, hns⟩ | rfl
    · exact Or.inr ⟨[], h₀, γ, hγ, hst, rfl⟩
    · exact absurd hst hns
    · exact Or.inr ⟨_, h₂, γ, hγ, hst, rfl⟩

example : pingSys.LanguageSynchronizable :=
  ping_synchronizable.languageSynchronizable

/-! ### A crossing system that is not language synchronizable -/

/-- Two messages: `true` goes from peer `0` to peer `1`, and `false` from peer `1` to peer `0`. -/
def crossMsgs : MessageSet Bool 2 where
  src b := if b then 0 else 1
  dst b := if b then 1 else 0
  src_ne_dst b := by cases b <;> decide

/-- Peer `i` first sends its message, then receives the other peer's message; its state counts
its actions. -/
def crossSys : System.{0, 0} crossMsgs where
  State _ := ℕ
  init _ := 0
  machine i := ⟨fun s x s' => s' = s + 1 ∧
    ((s = 0 ∧ x.1 = .send (decide (i = 0))) ∨ (s = 1 ∧ x.1 = .recv (decide (i = 1))))⟩

theorem cross_send_mem_traces : [Action.send true] ∈ crossSys.traces := by
  refine crossSys.mem_traces_iff.2
    ⟨_, LTS.MTr.single _ (System.Step.send (S := crossSys) _ true (1 : ℕ) ?_)⟩
  simp [crossSys, crossMsgs, System.initConfig]

theorem cross_not_sends_true : [true] ∉ sends '' crossSys.boundedTraces 0 := by
  rintro ⟨τ, ⟨hτ, w, rfl⟩, hw⟩
  rw [sends_flatMap] at hw
  subst hw
  obtain ⟨-, hpeer⟩ := (crossSys.isTrace_iff _).1 hτ
  obtain ⟨s, hs⟩ := hpeer 1
  rw [show List.flatMap (fun a => [Action.send a, Action.recv a]) [true] =
      [Action.send true] ++ [Action.recv true] from rfl, MessageSet.onPeer_append,
    MessageSet.onPeer_singleton, MessageSet.onPeer_singleton] at hs
  have h₀ : crossMsgs.peer (Action.send true) = 1 ↔ False := by decide
  have h₁ : crossMsgs.peer (Action.recv true) = 1 ↔ True := by decide
  rw [dite_eq_right_of_eq_false (propext h₀), dite_eq_left_of_eq_true (propext h₁),
    List.nil_append, LTS.MTr.singleton_iff] at hs
  simp only [crossSys] at hs
  obtain ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩ := hs
  · simp at h
  · exact absurd h (by decide)

theorem cross_not_languageSynchronizable : ¬ crossSys.LanguageSynchronizable := by
  intro h
  exact cross_not_sends_true (h ▸ ⟨_, cross_send_mem_traces, rfl⟩)

theorem cross_not_synchronizable : ¬ crossSys.Synchronizable :=
  fun h => cross_not_languageSynchronizable h.languageSynchronizable

end Cslib.Distributed.CommunicatingMachines.Tests
