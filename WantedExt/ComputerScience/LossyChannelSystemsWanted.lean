/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Function.Basic

/-!
# Lossy channel systems

Finite control and alphabets with unbounded FIFO channel contents, spontaneous message losses,
and infinite computations that repeat deadlocked states.
-/

@[expose] public section

namespace Cslib.LossyChannelSystemsWanted

/-- A transition operation over actions `A`, channels `C` and messages `M`: `send c m` sends the
message `m` on channel `c`, `receive c m` receives `m` from channel `c`, and `action a` performs
the visible action `a` when `a = some a'` or the internal action `τ` when `a = none`. -/
inductive Operation (A C M : Type*) where
  | send (channel : C) (message : M)
  | receive (channel : C) (message : M)
  | action (label : Option A)

/-- A control state and an arbitrary finite message word for every channel. -/
def GlobalState (S C M : Type*) := S × (C → List M)

/-- Operational semantics of a lossy channel system with initial control state `s₀` and
transition table `δ`. The initial global state is `s₀` with every channel empty. A step either
sends `m` on `c` along a send transition of `δ`, appending `m` at the tail of channel `c`;
receives `m` from `c` along a receive transition of `δ`, removing `m` from the head of channel
`c`; loses one message anywhere in one channel without changing the control state; or performs
an action transition of `δ` without changing the channels. A computation is an infinite
sequence of global states that starts at the initial state and at each step either takes a
step or, at a state with no step, repeats it. The outer label `none` denotes send, receive or
loss; `some none` denotes `τ`, and `some (some a)` denotes the visible action `a`. -/
structure Semantics {S A C M : Type*} [DecidableEq C]
    (s₀ : S) (δ : Finset (S × Operation A C M × S)) where
  initial : GlobalState S C M
  initial_eq : initial = (s₀, fun _ => [])
  lts : LTS (GlobalState S C M) (Option (Option A))
  step_iff : ∀ (p q : GlobalState S C M) (label : Option (Option A)),
    lts.Tr p label q ↔
      (∃ (c : C) (m : M),
        (p.1, Operation.send c m, q.1) ∈ δ ∧ label = none ∧
        q.2 = Function.update p.2 c (p.2 c ++ [m])) ∨
      (∃ (c : C) (m : M) (w : C → List M),
        (p.1, Operation.receive c m, q.1) ∈ δ ∧ label = none ∧
        p.2 = Function.update w c (m :: w c) ∧ q.2 = w) ∨
      (∃ (c : C) (m : M) (x y : List M),
        label = none ∧ q.1 = p.1 ∧ p.2 c = x ++ m :: y ∧
        q.2 = Function.update p.2 c (x ++ y)) ∨
      (∃ a : Option A,
        (p.1, Operation.action a, q.1) ∈ δ ∧ label = some a ∧ q.2 = p.2)
  IsComputation : (ℕ → GlobalState S C M) → Prop
  computation_iff : ∀ γ : ℕ → GlobalState S C M,
    IsComputation γ ↔ γ 0 = initial ∧ ∀ n : ℕ,
      lts.UnlabelledTr (γ n) (γ (n + 1)) ∨
        (lts.IsTerminal (γ n) ∧ γ (n + 1) = γ n)

end Cslib.LossyChannelSystemsWanted
