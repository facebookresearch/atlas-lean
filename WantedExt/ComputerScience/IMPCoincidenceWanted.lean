/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.IMP.Syntax
public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace Cslib.IMP

/-- The natural-number variable identifiers occurring syntactically in an arithmetic expression. -/
def AExp.vars : AExp → Finset Nat
  | .const _ => ∅
  | .var x => {x}
  | .add left right => left.vars ∪ right.vars
  | .sub left right => left.vars ∪ right.vars
  | .mul left right => left.vars ∪ right.vars

/-- The variable identifiers occurring syntactically in a Boolean expression, including both
operands of every comparison and conjunction, irrespective of their values. -/
def BExp.vars : BExp → Finset Nat
  | .truth _ => ∅
  | .eq left right => left.vars ∪ right.vars
  | .le left right => left.vars ∪ right.vars
  | .not body => body.vars
  | .and left right => left.vars ∪ right.vars

/-- **State coincidence for IMP expressions.** Two states agreeing on the variables of an
arithmetic expression give it the same natural-number value; two states agreeing on the
variables of a Boolean expression give it the same Boolean value. Agreement is required only
on syntactically occurring variables, and is vacuous for variable-free expressions.

Source: T. Nipkow and G. Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014;
revised January 21, 2026, §10.3.2, Lemma 10.17 (coincidence),
https://concrete-semantics.org/concrete-semantics.pdf. -/
theorem_wanted eval_coincidence (s₁ s₂ : State) :
    (∀ (a : AExp) (h_arith : ∀ x : Nat, x ∈ a.vars → s₁ x = s₂ x),
      a.eval s₁ = a.eval s₂) ∧
    (∀ (b : BExp) (h_bool : ∀ x : Nat, x ∈ b.vars → s₁ x = s₂ x),
      b.eval s₁ = b.eval s₂)

end Cslib.IMP
