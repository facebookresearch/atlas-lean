/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.IMP.Coincidence
public import Mathlib.Data.Set.Basic

/-!
# Gen and kill sets of an IMP command
-/

@[expose] public section

namespace Cslib.IMP

def KillSpec (kill : Cmd → Set Nat) : Prop :=
  kill .skip = ∅
    ∧ (∀ (x : Nat) (a : AExp), kill (.assign x a) = {x})
    ∧ (∀ (c₁ c₂ : Cmd), kill (.seq c₁ c₂) = kill c₁ ∪ kill c₂)
    ∧ (∀ (b : BExp) (c₁ c₂ : Cmd), kill (.ite b c₁ c₂) = kill c₁ ∩ kill c₂)
    ∧ (∀ (b : BExp) (c : Cmd), kill (.while b c) = ∅)

def GenSpec (kill gen : Cmd → Set Nat) : Prop :=
  gen .skip = ∅
    ∧ (∀ (x : Nat) (a : AExp), gen (.assign x a) = {v | AExp.Occurs v a})
    ∧ (∀ (c₁ c₂ : Cmd), gen (.seq c₁ c₂) = gen c₁ ∪ (gen c₂ \ kill c₁))
    ∧ (∀ (b : BExp) (c₁ c₂ : Cmd),
        gen (.ite b c₁ c₂) = {v | BExp.Occurs v b} ∪ gen c₁ ∪ gen c₂)
    ∧ (∀ (b : BExp) (c : Cmd),
        gen (.while b c) = {v | BExp.Occurs v b} ∪ gen c)

def GenKillAnalysisSpec (kill gen : Cmd → Set Nat)
    (analysis : Cmd → Set Nat → Set Nat) : Prop :=
  ∀ (c : Cmd) (S : Set Nat), analysis c S = gen c ∪ (S \ kill c)

/-- **Gen and kill sets of an IMP command.** For an IMP command `c` (`Cslib.IMP.Cmd`),
`kill c : Set Nat` is the set of variables definitely written by `c` and `gen c : Set Nat`
the set of variables `c` may read before writing them, with `vars(a) = {v | AExp.Occurs v a}`
for arithmetic `a` and `vars(b) = {v | BExp.Occurs v b}` for Boolean `b`:
`kill skip = ∅`, `gen skip = ∅`;
`kill (x := a) = {x}`, `gen (x := a) = vars(a)`;
`kill (c₁; c₂) = kill c₁ ∪ kill c₂`, `gen (c₁; c₂) = gen c₁ ∪ (gen c₂ \ kill c₁)`;
`kill (if b then c₁ else c₂) = kill c₁ ∩ kill c₂`,
`gen (if b then c₁ else c₂) = vars(b) ∪ gen c₁ ∪ gen c₂`;
`kill (while b do c) = ∅`, `gen (while b do c) = vars(b) ∪ gen c`.
A gen/kill analysis is `A c S = gen c ∪ (S \ kill c)`.

Source: T. Nipkow and G. Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014,
revised January 21, 2026, http://concrete-semantics.org/concrete-semantics.pdf,
Section 10.3.1, the definitions of `kill` and `gen` and of gen/kill analyses. -/
def_wanted impGenKill :
  { kg : (Cmd → Set Nat) × (Cmd → Set Nat) × (Cmd → Set Nat → Set Nat) //
    KillSpec kg.1 ∧ GenSpec kg.1 kg.2.1 ∧ GenKillAnalysisSpec kg.1 kg.2.1 kg.2.2 }

end Cslib.IMP
