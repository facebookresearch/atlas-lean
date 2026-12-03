/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Realtime alternating one-counter automata
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace Cslib.RealtimeA1CAWanted

/-- A state is existential or universal. -/
inductive StateKind where
  | ex : StateKind
  | univ : StateKind
deriving DecidableEq

/-- Whether the counter is zero (`0`) or nonzero (`±`). -/
inductive CounterTest where
  | zero : CounterTest
  | nonzero : CounterTest
deriving DecidableEq

/-- The counter increments `-1`, `0` and `+1`. -/
inductive CounterIncr where
  | dec : CounterIncr
  | zero : CounterIncr
  | inc : CounterIncr
deriving DecidableEq

/-- The integer added to the counter by an increment. -/
def CounterIncr.toInt : CounterIncr → Int
  | .dec => -1
  | .zero => 0
  | .inc => 1

/-- The end-markers `⊢` (left) and `⊣` (right). -/
inductive EndMarker where
  | left : EndMarker
  | right : EndMarker
deriving DecidableEq

/-- The extended alphabet `Σ̃ = Σ ∪ {⊢, ⊣}`. The markers are separate
constructors, so they lie outside `Σ` by construction. -/
inductive ExtSym (Symbol : Type*) where
  | sym : Symbol → ExtSym Symbol
  | marker : EndMarker → ExtSym Symbol
deriving DecidableEq

/-- A configuration: the current state, the head position (an index into the
framed input `⊢w⊣`), and the counter value. -/
structure Config (S : Type*) where
  state : S
  pos : ℕ
  counter : Int

/-- A realtime alternating finite automaton `(S, Σ, δ, s₁, sₐ)`. -/
structure RealtimeAFA (Symbol S : Type*) [Fintype Symbol] [Fintype S] where
  /-- Each state is existential or universal. -/
  kind : S → StateKind
  /-- The initial state `s₁`. -/
  init : S
  /-- The accepting state `sₐ`. -/
  accept : S
  /-- `δ : S × Σ̃ → 𝒫(S)`, as a finite set since `S` is finite. -/
  trans : S → ExtSym Symbol → Finset S

/-- A realtime alternating one-counter automaton: a realtime AFA with an
integer counter, initially `0`. -/
structure RealtimeA1CA (Symbol S : Type*) [Fintype Symbol] [Fintype S] where
  /-- Each state is existential or universal. -/
  kind : S → StateKind
  /-- The initial state `s₁`. -/
  init : S
  /-- The accepting state `sₐ`. -/
  accept : S
  /-- `δ : S × Σ̃ × {0, ±} → 𝒫(S × {-1, 0, 1})`, as a finite set since `S`
  is finite. The third argument says whether the counter is zero or
  nonzero, and each chosen pair gives the next state and the increment
  added to the counter on that branch. -/
  trans : S → ExtSym Symbol → CounterTest → Finset (S × CounterIncr)

/-- The zero/nonzero test applied to a counter value. -/
def counterTest (c : Int) : CounterTest :=
  if c = 0 then CounterTest.zero else CounterTest.nonzero

/-- An input `w ∈ Σ*` is read as `⊢w⊣`. -/
def extendInput {Symbol : Type*} (w : List Symbol) : List (ExtSym Symbol) :=
  ExtSym.marker EndMarker.left :: (w.map ExtSym.sym) ++ [ExtSym.marker EndMarker.right]

/-- The acceptance predicate of a realtime alternating one-counter automaton:
`a1ca_accepts A w` holds when `A` accepts the input word `w`. The input is
read once, left to right, as `⊢w⊣` (`extendInput`); the counter starts at
`0`. The head moves one symbol to the right per input symbol. On each symbol
`σ` of `extendInput w`, the automaton makes exactly two steps (source
Section 2: "The automaton spends two steps on each symbol"): each step, from
state `s` with counter value `c`, branches over the pairs `(s', d)` in
`A.trans s σ (counterTest c)`, moves to `s'` and adds `d.toInt` to the
counter, and the counter is re-tested before the second step; the head
advances to the next symbol only after the second step. A one-step behaviour
on a symbol is obtained by a pass-through transition, which reconciles this
with Section 1's "at most two steps", so that the automaton can make an
existential and a universal choice on the same symbol. The computation on `w`
is a tree of configurations (`Config`) rooted at `⟨A.init, 0, 0⟩` (initial
state `s₁`, head on `⊢`, counter `0`): a leaf is true when the computation
ends, after reading `⊣`, in the accepting state `A.accept`, and false
otherwise; an existential node (`StateKind.ex`) is true when some child is
true and a universal node (`StateKind.univ`) when all children are true,
reading `some`/`all` in the standard way. The automaton accepts `w` when the
root is true. The automaton is unary when `|Σ| = 1` (`IsUnary`); the emptiness
problem asks whether it accepts no input (`IsEmpty` applied to this
predicate). Finiteness of `Σ` and `S` is by the `Fintype` instances;
`Finset` models `𝒫` since `S` is finite.

Source: H. G. Demirci, M. Hirvensalo, K. Reinhardt, A. C. C. Say and
A. Yakaryılmaz, "Alternating, private alternating, and quantum alternating
realtime automata", Logical Methods in Computer Science 15(3), 2019, paper 22,
doi 10.23638/LMCS-15(3:22)2019 (arXiv:1407.0334v5), Section 2 (the
definitions of realtime AFAs and A1CAs, with exactly two steps per symbol)
and the conventions of Section 1 (end-markers `⊢`, `⊣` with
`Σ̃ = Σ ∪ {⊢, ⊣}`; "at most two steps" recovered by pass-through
transitions). -/
public def_wanted a1ca_accepts {Symbol S : Type*} [Fintype Symbol] [Fintype S]
    (A : RealtimeA1CA Symbol S) (w : List Symbol) : Prop

/-- An A1CA is unary when `|Σ| = 1`. -/
def IsUnary (Symbol : Type*) [Fintype Symbol] : Prop :=
  Fintype.card Symbol = 1

/-- The emptiness problem: whether the automaton accepts no input, for a
given acceptance predicate (applied to `❰a1ca_accepts❱` for this model). -/
def IsEmpty {Symbol S : Type*} [Fintype Symbol] [Fintype S]
    (acc : RealtimeA1CA Symbol S → List Symbol → Prop) (A : RealtimeA1CA Symbol S) : Prop :=
  ∀ w : List Symbol, ¬ acc A w

end Cslib.RealtimeA1CAWanted
