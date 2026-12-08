/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.IMP.Coincidence
public import CSLibExt.Languages.IMP.Syntax
public import Mathlib.Data.Set.Basic

@[expose] public section

namespace Cslib.IMP

namespace Cmd

/-- **Live variables of an IMP command.** Construct the live-before analysis `L` relative to
any set `X` of variables read after a command, and its complementary dead-variable predicate.
The five recursive clauses cover skip, assignment, backward sequencing, both conditional
branches, and while loops. Assignment always includes the variables occurring in its
right-hand side; Boolean guards are not evaluated. The loop clause is
`{v | BExp.Occurs v b} ∪ X ∪ L(c, X)`.

This is the syntactic analysis of Tobias Nipkow and Gerwin Klein, *Concrete Semantics with
Isabelle/HOL*, Springer, 2014, §10.3 (revision of January 21, 2026),
https://concrete-semantics.org/concrete-semantics.pdf. -/
def_wanted liveVariables :
    Σ L : Cmd → Set Nat → Set Nat,
      { dead : Cmd → Set Nat → Nat → Prop //
        (∀ X : Set Nat, L .skip X = X) ∧
        (∀ (x : Nat) (a : AExp) (X : Set Nat),
          L (.assign x a) X = {v | AExp.Occurs v a} ∪ (X \ {x})) ∧
        (∀ (c₁ c₂ : Cmd) (X : Set Nat),
          L (.seq c₁ c₂) X = L c₁ (L c₂ X)) ∧
        (∀ (b : BExp) (c₁ c₂ : Cmd) (X : Set Nat),
          L (.ite b c₁ c₂) X = {v | BExp.Occurs v b} ∪ L c₁ X ∪ L c₂ X) ∧
        (∀ (b : BExp) (c : Cmd) (X : Set Nat),
          L (.while b c) X = {v | BExp.Occurs v b} ∪ X ∪ L c X) ∧
        (∀ (c : Cmd) (X : Set Nat) (x : Nat), dead c X x ↔ x ∉ L c X) }

end Cmd

end Cslib.IMP
