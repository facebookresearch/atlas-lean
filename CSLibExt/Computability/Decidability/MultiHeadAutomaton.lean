/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.Language
public import Mathlib.Logic.Relation
public import Mathlib.Basic.Sign.Defs

/-!
# Multi-head finite automata

The heads read a single word between two end markers. Each transition reads all heads at once,
changes the state, and assigns a separate move to each head. The heads start at position `1`,
which is the right end marker when the word is empty. Reaching a final state is not by itself
acceptance: the automaton must also halt there.

Reference: M. Holzer, M. Kutrib, and A. Malcher, *Multi-head finite automata: characterizations,
concepts and open problems*, EPTCS 1 (2009), 93–107, §2, Definition 1 and the acceptance
convention on pp. 94–95, [arXiv:0906.3051v1](https://arxiv.org/abs/0906.3051v1).
-/

@[expose] public section

namespace Cslib.Automata

open scoped Computability

/-- The tape alphabet has distinct left and right end markers in addition to input letters. -/
inductive HeadSymbol (α : Type*) where
  | leftEnd
  | letter (a : α)
  | rightEnd
  deriving DecidableEq

/-- A nondeterministic automaton with `k` heads on one read-only input tape.
A transition set may be empty, which represents an undefined transition. -/
structure MultiHeadAutomaton (α State : Type*) (k : ℕ) [Finite α] [Finite State] where
  /-- There is at least one head. -/
  heads_pos : 0 < k
  /-- The unique starting state of the finite control. -/
  start : State
  /-- States in which a halting computation accepts. -/
  final : Set State
  /-- Allowed new states and head moves (`-1` left, `0` stay, `1` right) for the current state
  and all scanned symbols. -/
  transitions : State → (Fin k → HeadSymbol α) → Set (State × (Fin k → SignType))
  /-- A command never moves a head outwards from an end marker. -/
  respectsEnds {s scanned command} : command ∈ transitions s scanned → ∀ i,
    (scanned i = .leftEnd → command.2 i ≠ -1) ∧ (scanned i = .rightEnd → command.2 i ≠ 1)

namespace MultiHeadAutomaton

variable {α : Type*}

/-- The input tape has a left marker, the letters of the word, and a right marker. -/
def tape (w : List α) : List (HeadSymbol α) :=
  .leftEnd :: (w.map HeadSymbol.letter ++ [.rightEnd])

/-- The tape is two cells longer than its input word. -/
@[simp] theorem length_tape (w : List α) : (tape w).length = w.length + 2 := by
  simp [tape, Nat.add_assoc]

/-- Read the symbol at a bounded tape position, counting the left marker as position zero. -/
def readTape (w : List α) (p : Fin (w.length + 2)) : HeadSymbol α :=
  (tape w).get (p.cast (length_tape w).symm)

/-- A configuration on input `w` contains the control state and one bounded position per head. -/
structure Config (State : Type*) (k : ℕ) (w : List α) where
  /-- Current state. -/
  state : State
  /-- Positions from `0` through `w.length + 1`, inclusive. -/
  pos : Fin k → Fin (w.length + 2)

variable {State : Type*} {k : ℕ} [Finite α] [Finite State]
variable (M : MultiHeadAutomaton α State k) {w : List α}

/-- All heads start at position `1`, just after the left end marker. -/
def initial (w : List α) : Config State k w :=
  ⟨M.start, fun _ => ⟨1, by omega⟩⟩

/-- A step uses one transition on the entire tuple of scanned symbols, applying its moves
simultaneously. Positions are added as integers, not modulo the tape length. -/
def Step (c c' : Config State k w) : Prop :=
  ∃ moves : Fin k → SignType,
    (c'.state, moves) ∈ M.transitions c.state (fun i => readTape w (c.pos i)) ∧
      ∀ i, (c'.pos i : ℤ) = (c.pos i : ℤ) + (moves i : ℤ)

/-- The automaton halts in a configuration when its scanned symbols admit no next command. -/
def Halted (c : Config State k w) : Prop :=
  M.transitions c.state (fun i => readTape w (c.pos i)) = ∅

/-- A word is accepted when a finite run reaches a final state with no next command. -/
def language : Language α :=
  {w | ∃ c : Config State k w, Relation.ReflTransGen M.Step (M.initial w) c ∧
    c.state ∈ M.final ∧ M.Halted c}

/-- The automaton is deterministic if each transition set contains at most one command. -/
def IsDeterministic : Prop := ∀ s scanned, (M.transitions s scanned).Subsingleton

/-- The automaton is one-way if none of its commands moves any head left. -/
def IsOneWay : Prop :=
  ∀ s scanned command, command ∈ M.transitions s scanned → ∀ i, command.2 i ≠ -1

/-- Two steps from the same configuration of a deterministic automaton have the same target. -/
theorem IsDeterministic.step_unique {M : MultiHeadAutomaton α State k}
    (h : M.IsDeterministic) {c u v : Config State k w} (hu : M.Step c u) (hv : M.Step c v) :
    u = v := by
  obtain ⟨mu, hmu, hpu⟩ := hu
  obtain ⟨mv, hmv, hpv⟩ := hv
  have e := h _ _ hmu hmv
  have hs : u.state = v.state := congrArg Prod.fst e
  have hm : mu = mv := congrArg Prod.snd e
  have hp : u.pos = v.pos := by
    funext i
    apply Fin.ext
    have h₁ := hpu i
    rw [hm] at h₁
    have h₂ := hpv i
    omega
  cases u
  cases v
  cases hs
  cases hp
  rfl

/-- No head position decreases in a step of a one-way automaton. -/
theorem IsOneWay.pos_le {M : MultiHeadAutomaton α State k} (h : M.IsOneWay)
    {c c' : Config State k w} (hs : M.Step c c') (i : Fin k) : c.pos i ≤ c'.pos i := by
  obtain ⟨moves, hm, hp⟩ := hs
  have e := hp i
  have hn := h _ _ _ hm i
  cases hm' : moves i with
  | neg => exact (hn hm').elim
  | zero => simp only [hm', SignType.cast] at e; omega
  | pos => simp only [hm', SignType.cast] at e; omega

end MultiHeadAutomaton

end Cslib.Automata
