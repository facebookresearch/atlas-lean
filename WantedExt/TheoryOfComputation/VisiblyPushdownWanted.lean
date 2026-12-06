/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.PDA.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.VisiblyPushdownWanted

/-- The three classes of input symbols in a pushdown alphabet. -/
inductive InputKind
  | call
  | return
  | local
deriving DecidableEq

/-- A partition into calls, returns, and local actions. -/
structure PushdownAlphabet (T : Type*) where
  kind : T → InputKind

/-- A finite visibly pushdown automaton, with states `Fin n` and stack symbols `Fin m`.
Call and local transitions do not inspect the stack. -/
structure VPA {T : Type*} (A : PushdownAlphabet T) (n m : ℕ) where
  initial : Finset (Fin n)
  final : Finset (Fin n)
  bottom : Fin m
  callTransition : Fin n → {a : T // A.kind a = .call} →
    Finset (Fin n × {γ : Fin m // γ ≠ bottom})
  returnTransition : Fin n → {a : T // A.kind a = .return} → Fin m → Finset (Fin n)
  localTransition : Fin n → {a : T // A.kind a = .local} → Finset (Fin n)

/-- One input-consuming transition, using the existing pushdown configuration type. -/
inductive VPA.Step {T : Type*} {A : PushdownAlphabet T} {n m : ℕ}
    (M : VPA A n m) :
    Cslib.Automata.PDA.Config T (Fin n) (Fin m) →
      Cslib.Automata.PDA.Config T (Fin n) (Fin m) → Prop
  | call {q q' : Fin n} {a : {a : T // A.kind a = .call}}
      {γ : {γ : Fin m // γ ≠ M.bottom}} {w : List T} {s : List (Fin m)}
      (h : (q', γ) ∈ M.callTransition q a) :
      M.Step ⟨q, a.val :: w, s⟩ ⟨q', w, γ.val :: s⟩
  | return_pop {q q' : Fin n} {a : {a : T // A.kind a = .return}}
      {γ : Fin m} {w : List T} {s : List (Fin m)}
      (hγ : γ ≠ M.bottom) (h : q' ∈ M.returnTransition q a γ) :
      M.Step ⟨q, a.val :: w, γ :: s⟩ ⟨q', w, s⟩
  | return_bottom {q q' : Fin n} {a : {a : T // A.kind a = .return}}
      {w : List T} (h : q' ∈ M.returnTransition q a M.bottom) :
      M.Step ⟨q, a.val :: w, [M.bottom]⟩ ⟨q', w, [M.bottom]⟩
  | local {q q' : Fin n} {a : {a : T // A.kind a = .local}}
      {w : List T} {s : List (Fin m)} (h : q' ∈ M.localTransition q a) :
      M.Step ⟨q, a.val :: w, s⟩ ⟨q', w, s⟩

/-- Acceptance by a run from an initial state to a final state, consuming all input. -/
def VPA.accepts {T : Type*} {A : PushdownAlphabet T} {n m : ℕ}
    (M : VPA A n m) : Language T :=
  {w | ∃ q ∈ M.initial, ∃ q' ∈ M.final, ∃ s : List (Fin m),
    Relation.ReflTransGen M.Step ⟨q, w, [M.bottom]⟩ ⟨q', [], s⟩}

/-- **Visibly pushdown automata and languages.** For a finite alphabet partitioned by `A`,
the visibly pushdown languages are exactly the languages accepted by some finite VPA.
The transition tables above encode calls pushing one non-bottom symbol, returns popping
one symbol or preserving the bottom-only stack, and local actions preserving the stack.
Runs start in any initial state with the bottom-only stack and accept in a final state
after consuming the word, with no restriction on the remaining stack. Finite state and
stack sets are represented by `Fin n` and `Fin m`; the distinguished bottom symbol ensures
the stack alphabet is nonempty. Each symbol has exactly one kind, so the three input
classes are disjoint and cover the alphabet.

Source: R. Alur and P. Madhusudan, "Visibly pushdown languages", STOC 2004,
full version of August 2005, §2.1, Definitions 1–2 and the intervening runs and acceptance:
https://www.cis.upenn.edu/~alur/Stoc04.pdf. -/
def_wanted visiblyPushdownLanguages {T : Type*} [Finite T] (A : PushdownAlphabet T) :
    {languages : Set (Language T) // ∀ L : Language T,
      L ∈ languages ↔ ∃ (n m : ℕ) (M : VPA A n m), M.accepts = L}

end Cslib.VisiblyPushdownWanted
