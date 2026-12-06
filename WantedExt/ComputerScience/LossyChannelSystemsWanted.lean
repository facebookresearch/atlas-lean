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

/-- Transition operations; `action none` is the internal action `τ`. -/
inductive Operation (A C M : Type*) where
  | send (channel : C) (message : M)
  | receive (channel : C) (message : M)
  | action (label : Option A)

/-- A control state and an arbitrary finite message word for every channel. -/
def GlobalState (S C M : Type*) := S × (C → List M)

/-- Exact operational semantics, retaining action labels and the deadlock computation convention.
The outer label `none` denotes send, receive or loss; `some none` denotes `τ`, and
`some (some a)` denotes the visible action `a`. -/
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

/-- **Lossy channel systems.** For finite control states `S`, actions `A`, channels `C` and
messages `M`, an initial control state `s₀` and a finite set `δ` of send, receive and
action transitions determine global states and their exact operational semantics. Initially
every channel is empty. Sending appends at the tail, receiving removes the specified head,
loss deletes one message anywhere without changing control, and actions (including `τ`)
leave all channels unchanged. A computation is an infinite sequence starting at the initial
global state and following genuine steps, with repetition permitted at deadlock. Here `γ 0`
represents the source's `γ₁`. Only `S` must be nonempty, as witnessed by `s₀`; channel lengths
have no fixed bound. Decidable equality on the finite channel type is used for channel updates.

Source: Parosh Aziz Abdulla and Bengt Jonsson, "Undecidable verification problems for programs
with unreliable channels", ICALP 1994, LNCS 820, pp. 316–327,
doi:10.1007/3-540-58201-0_78, Definition 2.1 and Section 2. -/
def_wanted lossy_channel_system_wanted {S A C M : Type*}
    [Fintype S] [Fintype A] [Fintype C] [Fintype M] [DecidableEq C]
    (s₀ : S) (δ : Finset (S × Operation A C M × S)) : Semantics s₀ δ

end Cslib.LossyChannelSystemsWanted
