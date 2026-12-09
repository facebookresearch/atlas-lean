/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Logics.Propositional.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder

@[expose] public section

namespace WantedExt.Logic.KripkeModelWanted

open Cslib.Logic.PL

universe u v

structure KripkeModelSpec (Atom : Type u) (State : Type v) [PartialOrder State] where
  isModel : (State → Atom → Prop) → Prop
  isModel_iff : ∀ valuation, isModel valuation ↔
    Nonempty State ∧ ∀ c c' p, c ≤ c' → valuation c p → valuation c' p
  forces : (State → Atom → Prop) → State → Proposition Atom → Prop
  forces_atom : ∀ valuation c p, forces valuation c (.atom p) ↔ valuation c p
  forces_falsum : ∀ valuation c, ¬ forces valuation c .falsum
  forces_and : ∀ valuation c φ ψ,
    forces valuation c (.and φ ψ) ↔ forces valuation c φ ∧ forces valuation c ψ
  forces_or : ∀ valuation c φ ψ,
    forces valuation c (.or φ ψ) ↔ forces valuation c φ ∨ forces valuation c ψ
  forces_imp : ∀ valuation c φ ψ,
    forces valuation c (.imp φ ψ) ↔ ∀ c', c ≤ c' → forces valuation c' φ → forces valuation c' ψ

def valid {Atom : Type u} {State : Type v} [PartialOrder State]
    (S : KripkeModelSpec Atom State) (valuation : State → Atom → Prop)
    (φ : Proposition Atom) : Prop :=
  ∀ c, S.forces valuation c φ

def validSet {Atom : Type u} {State : Type v} [PartialOrder State]
    (S : KripkeModelSpec Atom State) (valuation : State → Atom → Prop)
    (Γ : Set (Proposition Atom)) : Prop :=
  ∀ ψ ∈ Γ, valid S valuation ψ

/-- Kripke models for intuitionistic propositional logic: a model is a nonempty partially
ordered set of states with a valuation relating states to propositional variables that is
persistent, that is, for all states `c` and `c'` and variables `p`, if `c ≤ c'` and `c`
forces `p` then `c'` forces `p`. Forcing extends the valuation to all formulas: `c` forces
an atom `p` iff the valuation holds at `c` and `p`; `c` never forces falsum; `c` forces
`φ ∧ ψ` iff `c` forces `φ` and `c` forces `ψ`; `c` forces `φ ∨ ψ` iff `c` forces `φ` or `c`
forces `ψ`; `c` forces `φ → ψ` iff for every `c' ≥ c`, if `c'` forces `φ` then `c'` forces
`ψ`; hence `c` forces `¬φ` iff no `c' ≥ c` forces `φ`. A formula is valid iff every state
forces it, and a set of formulas is valid iff every member is valid.

Source: M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*,
lecture notes (1998), published by Elsevier (2006), Studies in Logic and the Foundations of
Mathematics 149, §2.5, Definitions 2.5.1 and 2.5.2 and the derived clause for negation. -/
public def_wanted kripkeModel (Atom : Type u) (State : Type v) [PartialOrder State] :
    KripkeModelSpec Atom State

end WantedExt.Logic.KripkeModelWanted
