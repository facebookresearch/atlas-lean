/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.IMP.Syntax

/-!
# Coincidence for IMP expressions

Two IMP states that agree on every variable syntactically occurring in an expression give
that expression the same value. The result covers both arithmetic and Boolean expressions;
for variable-free expressions there is no agreement condition. We use `Cslib.IMP`'s
natural-number identifiers and values, including truncated subtraction, and its arithmetic
and Boolean constructors in place of the textbook's syntax.

## References

* Tobias Nipkow and Gerwin Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014;
  [revised January 21, 2026](https://concrete-semantics.org/concrete-semantics.pdf),
  §10.1, p. 147 (variables of expressions), and §10.3.2, Lemma 10.17, p. 168 (coincidence).
-/

public section

namespace Cslib.IMP

/-- **Variables of an IMP arithmetic expression.** `AExp.Occurs x a` means that the
natural-number variable identifier `x` is a variable leaf of `a`. Constants have no variables;
addition, subtraction, and multiplication take the union of their operands' variables. -/
inductive AExp.Occurs (x : Nat) : AExp → Prop where
  /-- **Variable.** The identifier `x` occurs in the variable expression for `x`. -/
  | var : Occurs x (.var x)
  /-- **Addition, left.** An identifier in the left summand occurs in the sum. -/
  | addLeft {a b : AExp} : Occurs x a → Occurs x (.add a b)
  /-- **Addition, right.** An identifier in the right summand occurs in the sum. -/
  | addRight {a b : AExp} : Occurs x b → Occurs x (.add a b)
  /-- **Subtraction, left.** An identifier in the minuend occurs in the difference. -/
  | subLeft {a b : AExp} : Occurs x a → Occurs x (.sub a b)
  /-- **Subtraction, right.** An identifier in the subtrahend occurs in the difference. -/
  | subRight {a b : AExp} : Occurs x b → Occurs x (.sub a b)
  /-- **Multiplication, left.** An identifier in the left factor occurs in the product. -/
  | mulLeft {a b : AExp} : Occurs x a → Occurs x (.mul a b)
  /-- **Multiplication, right.** An identifier in the right factor occurs in the product. -/
  | mulRight {a b : AExp} : Occurs x b → Occurs x (.mul a b)

/-- **Variables of an IMP Boolean expression.** `BExp.Occurs x b` means that the
natural-number variable identifier `x` occurs in `b`. Truth constants have no variables;
negation preserves the operand's variables, and conjunction and the two arithmetic comparisons
use the union of both operands' variables, regardless of the operands' values. -/
inductive BExp.Occurs (x : Nat) : BExp → Prop where
  /-- **Equality, left.** An identifier in the left operand occurs in the equality test. -/
  | eqLeft {a b : AExp} : AExp.Occurs x a → Occurs x (.eq a b)
  /-- **Equality, right.** An identifier in the right operand occurs in the equality test. -/
  | eqRight {a b : AExp} : AExp.Occurs x b → Occurs x (.eq a b)
  /-- **Order, left.** An identifier in the left operand occurs in the `≤` test. -/
  | leLeft {a b : AExp} : AExp.Occurs x a → Occurs x (.le a b)
  /-- **Order, right.** An identifier in the right operand occurs in the `≤` test. -/
  | leRight {a b : AExp} : AExp.Occurs x b → Occurs x (.le a b)
  /-- **Negation.** An identifier in a Boolean expression occurs in its negation. -/
  | not {b : BExp} : Occurs x b → Occurs x (.not b)
  /-- **Conjunction, left.** An identifier in the left conjunct occurs in the conjunction. -/
  | andLeft {a b : BExp} : Occurs x a → Occurs x (.and a b)
  /-- **Conjunction, right.** An identifier in the right conjunct occurs in the conjunction. -/
  | andRight {a b : BExp} : Occurs x b → Occurs x (.and a b)

/-- **Coincidence for IMP expressions.** Let `s₁` and `s₂` be states mapping natural-number
variable identifiers to natural numbers. For every arithmetic expression `a`, if `s₁ x = s₂ x`
for every identifier `x` occurring in `a`, then `a.eval s₁ = a.eval s₂` (with truncated natural
subtraction). Separately, for every Boolean expression `b`, agreement on every identifier
occurring in `b` gives `b.eval s₁ = b.eval s₂`. Each agreement hypothesis is vacuous for
variable-free expressions and imposes nothing on identifiers outside that expression.

This is Tobias Nipkow and Gerwin Klein, *Concrete Semantics with Isabelle/HOL*, §10.3.2,
Lemma 10.17 (revised January 21, 2026), for the existing `Cslib.IMP` syntax and evaluation. -/
theorem eval_coincidence (s₁ s₂ : State) :
    (∀ a : AExp, (∀ x, AExp.Occurs x a → s₁ x = s₂ x) → a.eval s₁ = a.eval s₂) ∧
    (∀ b : BExp, (∀ x, BExp.Occurs x b → s₁ x = s₂ x) → b.eval s₁ = b.eval s₂) := by
  have ha (a : AExp) (h : ∀ x, AExp.Occurs x a → s₁ x = s₂ x) : a.eval s₁ = a.eval s₂ := by
    induction a with
    | const n => simp only [AExp.eval_const]
    | var x => simpa only [AExp.eval_var] using h x .var
    | add a b ih₁ ih₂ =>
      simp only [AExp.eval_add, ih₁ (fun x hx => h x (.addLeft hx)),
        ih₂ (fun x hx => h x (.addRight hx))]
    | sub a b ih₁ ih₂ =>
      simp only [AExp.eval_sub, ih₁ (fun x hx => h x (.subLeft hx)),
        ih₂ (fun x hx => h x (.subRight hx))]
    | mul a b ih₁ ih₂ =>
      simp only [AExp.eval_mul, ih₁ (fun x hx => h x (.mulLeft hx)),
        ih₂ (fun x hx => h x (.mulRight hx))]
  refine ⟨ha, ?_⟩
  intro b h
  induction b with
  | truth value => simp only [BExp.eval_truth]
  | eq a b =>
    apply Bool.eq_iff_iff.mpr
    simp only [BExp.eval_eq_eq_true, ha a (fun x hx => h x (.eqLeft hx)),
      ha b (fun x hx => h x (.eqRight hx))]
  | le a b =>
    apply Bool.eq_iff_iff.mpr
    simp only [BExp.eval_le_eq_true, ha a (fun x hx => h x (.leLeft hx)),
      ha b (fun x hx => h x (.leRight hx))]
  | not b ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [BExp.eval_not_eq_true, ih (fun x hx => h x (.not hx))]
  | and a b ih₁ ih₂ =>
    apply Bool.eq_iff_iff.mpr
    simp only [BExp.eval_and_eq_true, ih₁ (fun x hx => h x (.andLeft hx)),
      ih₂ (fun x hx => h x (.andRight hx))]

end Cslib.IMP
