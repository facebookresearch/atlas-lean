/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ProductiveUnitChainPumping
public meta import CSLibExt.Computability.Languages.ProductiveUnitChainPumping

open UnitDetour
example {T : Type*} (g : ContextFreeGrammar T) (a : g.NT) : path g a [] a := rfl
example {T : Type*} (g : ContextFreeGrammar T) (a b : g.NT) :
    path g a [b] b ↔ (⟨a,[Symbol.nonterminal b]⟩ : ContextFreeRule T g.NT) ∈ g.rules := by
  simp [path]
example {T : Type*} (g : ContextFreeGrammar T) (a : g.NT)
    (loop : (⟨a,[Symbol.nonterminal a]⟩ : ContextFreeRule T g.NT) ∈ g.rules) (n : Nat) :
    path g a (List.replicate n a) a := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,path,loop] using ih
