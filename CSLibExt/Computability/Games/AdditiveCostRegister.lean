/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Finite.Defs

/-!
# Additive cost register automata and reachability games

An update reads one old register and adds a constant. The automaton updates all registers
simultaneously, and the final state's output instruction either reads a register and adds a
constant or leaves the word without a value. In the reachability game the system chooses an
input symbol using the history of control states; the environment chooses the next state.

See Alur and Raghothaman, [Decision problems for additive regular functions][source], Definitions
1 and 10. Finite maximal plays that do not reach an affordable output are losing for the system.

[source]: https://arxiv.org/abs/1304.7029v1
-/

@[expose] public section

namespace Cslib.Games.AdditiveCostRegister

/-- A control state together with the current values of the registers. -/
structure Config (Q R D : Type*) where
  /-- The finite control state. -/
  state : Q
  /-- Current values, one per register. -/
  value : R → D

variable {Q A R D : Type*}

/-- Read the specified register from the old valuation and add the specified constant. -/
def read [Add D] (v : R → D) (op : R × D) : D :=
  v op.1 + op.2

/-- Apply all the instructions to the same old valuation. In particular, a copy in one
instruction never sees a value written by another instruction in this update. -/
def applyUpdate [Add D] (v : R → D) (u : R → R × D) : R → D :=
  fun r => read v (u r)

/-- A deterministic additive cost register automaton over `D` (typically `ℤ` or `ℕ`). The
accepting states are exactly those with an output instruction, and at least one has one. -/
structure Machine (Q A R D : Type*) [Finite Q] [Finite A] [Finite R] where
  /-- The initial state. -/
  start : Q
  /-- The next state for this input symbol. -/
  next : Q → A → Q
  /-- Copy-and-add instruction for each destination register. -/
  update : Q → A → R → R × D
  /-- Output instruction at an accepting state. -/
  output : Q → Option (R × D)
  /-- The set of accepting states is nonempty. -/
  hasOutput : ∃ q, (output q).isSome

variable [Finite Q] [Finite A] [Finite R]

/-- Start a deterministic automaton with every register zero. -/
def Machine.initial [Zero D] (M : Machine Q A R D) : Config Q R D :=
  ⟨M.start, fun _ => 0⟩

/-- Read one symbol and make the corresponding simultaneous update. -/
def Machine.step [Add D] (M : Machine Q A R D) (c : Config Q R D) (a : A) : Config Q R D :=
  ⟨M.next c.state a, applyUpdate c.value (M.update c.state a)⟩

/-- Evaluate from the initial configuration. Return `none` exactly when the final state has
no output instruction. -/
def Machine.eval [Zero D] [Add D] (M : Machine Q A R D) (w : List A) : Option D :=
  let c := w.foldl M.step M.initial
  (M.output c.state).map (read c.value)

/-- A reachability game on an additive cost register automaton. The game domain `D` can be
instantiated with `ℕ` or `ℤ`; update constants and output constants have that same type. -/
structure Game (Q A R D : Type*) [Finite Q] [Finite A] [Finite R] [Nonempty A] [Nonempty R] where
  /-- The initial state. -/
  start : Q
  /-- Possible successor states after an input symbol. -/
  edge : Q → A → Q → Prop
  /-- Simultaneous instructions for the chosen edge. -/
  update {q : Q} {a : A} {q' : Q} : edge q a q' → R → R × D
  /-- Output instructions, defined exactly at the accepting states. -/
  output : Q → Option (R × D)

/-- A system strategy takes the earlier control states in chronological order and the current
control state. It chooses a symbol before the environment selects the edge. -/
abbrev Strategy (Q A : Type*) := List Q → Q → A

variable [Nonempty A] [Nonempty R] (G : Game Q A R D)

/-- Start a reachability game with every register zero. -/
def Game.initial [Zero D] : Config Q R D :=
  ⟨G.start, fun _ => 0⟩

/-- A labelled game step consists of an admissible edge and its simultaneous update. -/
def Game.Step [Add D] (c : Config Q R D) (a : A) (c' : Config Q R D) : Prop :=
  ∃ h : G.edge c.state a c'.state, c'.value = applyUpdate c.value (G.update h)

/-- A configuration is an affordable target if its state's output is defined and the value of
that instruction is at most the budget. -/
def Game.IsTarget [Add D] [LE D] (c : Config Q R D) (budget : D) : Prop :=
  ∃ op, G.output c.state = some op ∧ read c.value op ≤ budget

/-- The step at index `n` selected by a strategy along a trace, with an explicit destination. -/
def Game.ChosenStep [Add D] (s : Strategy Q A) (run : ℕ → Config Q R D) (n : ℕ)
    (dest : Config Q R D) : Prop :=
  G.Step (run n) (s ((List.range n).map fun i => (run i).state) (run n).state) dest

/-- All steps before index `n` agree with the strategy. Values of `run` after `n` are unused. -/
def Game.FollowsThrough [Add D] (s : Strategy Q A) (run : ℕ → Config Q R D) (n : ℕ) : Prop :=
  ∀ i < n, G.ChosenStep s run i (run (i + 1))

/-- A strategy wins from `start` at `budget` if every infinite consistent play reaches an
 affordable target, and every finite consistent prefix that cannot be extended using the next
 chosen symbol reaches such a target by its last configuration. -/
def Game.WinsWithBudget [Add D] [LE D] (s : Strategy Q A) (start : Config Q R D)
    (budget : D) : Prop :=
  (∀ run, run 0 = start → (∀ i, G.ChosenStep s run i (run (i + 1))) →
    ∃ i, G.IsTarget (run i) budget) ∧
  ∀ run n, run 0 = start → G.FollowsThrough s run n →
    (¬ ∃ dest, G.ChosenStep s run n dest) → ∃ i ≤ n, G.IsTarget (run i) budget

/-- The system has a budget-winning strategy from the initial configuration. -/
def Game.HasWinningStrategy [Zero D] [Add D] [LE D] (budget : D) : Prop :=
  ∃ s, G.WinsWithBudget s G.initial budget

end Cslib.Games.AdditiveCostRegister
