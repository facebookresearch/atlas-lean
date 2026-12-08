/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.IMP.ArithmeticAssertions
public import CSLibExt.Languages.IMP.ArithmeticAssertionBridge

@[expose] public section

namespace Cslib.IMP.FirstOrderArithmetic

open FirstOrder FirstOrder.Language

/-- Numerical expressions of Cook's while language are arithmetic terms. -/
abbrev NumericalExpression := ArithmeticLanguage.Term Nat

/-- Boolean expressions of Cook's while language are quantifier-free arithmetic formulas. -/
abbrev BooleanExpression := {φ : ArithmeticLanguage.Formula Nat // φ.IsQF}

/-- A finite simultaneous replacement, extended by the identity at all other variables.
For distinct `y`, the selected index is unique. Replacement terms are inserted in one pass. -/
noncomputable def replacement {k : Nat} (y : Fin k → Nat)
    (t : Fin k → NumericalExpression) (x : Nat) : NumericalExpression :=
  if h : ∃ i, y i = x then t h.choose else .var x

/-- **First-order arithmetic as an assertion language.** The signature has exactly two constants
and two binary functions, represented by `false` and `true`: respectively `0`, `1` and `+`, `*`.
Its only relation symbol is binary `<`; equality is logical equality. The conclusions explicitly
fix the usual integer meanings of every symbol and the satisfaction rules for atoms, logical
connectives and quantifiers. Stores `σ : Nat → Int` assign arbitrary integers to program variables,
and quantified variables range over all integers. Numerical and Boolean expressions are
respectively `NumericalExpression` and `BooleanExpression`.

For distinct variables `y`, simultaneous substitution inserts the corresponding terms and leaves
all other variables unchanged. Replacement terms are evaluated in the original store. Formula
substitution changes only free variables and retains the bound-variable valuation `xs`, so
replacement terms cannot be captured. Mathlib represents bound variables separately by de Bruijn
levels, replacing the source's bound-variable renaming convention.

Source: S. A. Cook, "Soundness and completeness of an axiom system for program verification",
SIAM Journal on Computing 7(1):70–90, 1978, Sections 2–3 and the substitution notation. -/
theorem_wanted assertionLanguage :
    (ArithmeticLanguage.Functions 0 = Bool) ∧
    (ArithmeticLanguage.Functions 2 = Bool) ∧
    (∀ n : Nat, n ≠ 0 → n ≠ 2 → IsEmpty (ArithmeticLanguage.Functions n)) ∧
    (ArithmeticLanguage.Relations 2 = Unit) ∧
    (∀ n : Nat, n ≠ 2 → IsEmpty (ArithmeticLanguage.Relations n)) ∧
    (∀ (σ : Nat → Int),
      (0 : NumericalExpression).realize σ = 0 ∧
      (1 : NumericalExpression).realize σ = 1 ∧
      (∀ x : Nat, (Term.var x : NumericalExpression).realize σ = σ x) ∧
      (∀ t u : NumericalExpression,
        (t + u).realize σ = t.realize σ + u.realize σ ∧
        (t * u).realize σ = t.realize σ * u.realize σ)) ∧
    (∀ (σ : Nat → Int) (t u : NumericalExpression),
      (ArithmeticLanguage.Holds (t.equal u) σ ↔ t.realize σ = u.realize σ) ∧
      (ArithmeticLanguage.Holds
        ((default : ArithmeticLanguage.Relations 2).formula₂ t u) σ ↔
          t.realize σ < u.realize σ)) ∧
    (∀ (σ : Nat → Int),
      (ArithmeticLanguage.Holds (⊥ : ArithmeticLanguage.Formula Nat) σ ↔ False) ∧
      (ArithmeticLanguage.Holds (⊤ : ArithmeticLanguage.Formula Nat) σ ↔ True) ∧
      (∀ φ ψ : ArithmeticLanguage.Formula Nat,
        (ArithmeticLanguage.Holds φ.not σ ↔ ¬ ArithmeticLanguage.Holds φ σ) ∧
        (ArithmeticLanguage.Holds (φ ⊓ ψ) σ ↔
          ArithmeticLanguage.Holds φ σ ∧ ArithmeticLanguage.Holds ψ σ) ∧
        (ArithmeticLanguage.Holds (φ ⊔ ψ) σ ↔
          ArithmeticLanguage.Holds φ σ ∨ ArithmeticLanguage.Holds ψ σ) ∧
        (ArithmeticLanguage.Holds (φ.imp ψ) σ ↔
          (ArithmeticLanguage.Holds φ σ → ArithmeticLanguage.Holds ψ σ)) ∧
        (ArithmeticLanguage.Holds (φ.iff ψ) σ ↔
          (ArithmeticLanguage.Holds φ σ ↔ ArithmeticLanguage.Holds ψ σ))) ∧
      (∀ φ : ArithmeticLanguage.BoundedFormula Nat 1,
        (ArithmeticLanguage.Holds φ.all σ ↔
          ∀ a : Int, φ.Realize σ (fun _ => a)) ∧
        (ArithmeticLanguage.Holds φ.ex σ ↔
          ∃ a : Int, φ.Realize σ (fun _ => a)))) ∧
    (∀ (n : Nat) (φ : ArithmeticLanguage.BoundedFormula Nat (n + 1))
        (σ : Nat → Int) (xs : Fin n → Int),
      (φ.all.Realize σ xs ↔ ∀ a : Int, φ.Realize σ (Fin.snoc xs a)) ∧
      (φ.ex.Realize σ xs ↔ ∃ a : Int, φ.Realize σ (Fin.snoc xs a))) ∧
    (∀ (k : Nat) (y : Fin k → Nat) (hy : Function.Injective y)
        (t : Fin k → NumericalExpression),
      (∀ i : Fin k, replacement y t (y i) = t i) ∧
      (∀ x : Nat, (∀ i : Fin k, y i ≠ x) → replacement y t x = .var x) ∧
      (∀ (E : NumericalExpression) (σ : Nat → Int),
        (E.subst (replacement y t)).realize σ =
          E.realize (fun x => (replacement y t x).realize σ)) ∧
      (∀ (φ : ArithmeticLanguage.Formula Nat) (σ : Nat → Int),
        ArithmeticLanguage.Holds (φ.subst (replacement y t)) σ ↔
          ArithmeticLanguage.Holds φ (fun x => (replacement y t x).realize σ)) ∧
      (∀ (n : Nat) (φ : ArithmeticLanguage.BoundedFormula Nat n)
          (σ : Nat → Int) (xs : Fin n → Int),
        (φ.subst (replacement y t)).Realize σ xs ↔
          φ.Realize (fun x => (replacement y t x).realize σ) xs))

end Cslib.IMP.FirstOrderArithmetic
