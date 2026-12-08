/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.PEG.Language
public import Mathlib.Order.Bounds.Defs

/-!
# Parsing expression grammars

The syntax and grammar data are `Cslib.PEG.Expr` and `Cslib.PEG.Grammar`. The wanted
specification characterizes their existing interpretation by closure and leastness,
and includes matching, failure, completeness, languages, and the derived syntax.
-/

@[expose] public section

namespace Cslib.PEG

open scoped Cslib.PEG

/-- Closure of a candidate interpretation under Ford's thirteen step-counted rules.
`some p` records consumption of `p`, while `none` records explicit failure.
Source: Bryan Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic
Foundation*, POPL 2004, §3.3, <https://bford.info/pub/lang/peg.pdf>. -/
def ClosedUnderRules {T N : Type*} (rules : N → Expr T N)
    (r : Expr T N → List T → Nat → Option (List T) → Prop) : Prop :=
  (∀ x : List T, r .epsilon x 1 (some [])) ∧
  (∀ (a : T) (x : List T), r (.terminal a) (a :: x) 1 (some [a])) ∧
  (∀ (a : T) (x : List T), x.head? ≠ some a → r (.terminal a) x 1 none) ∧
  (∀ (A : N) (x : List T) (n : Nat) (o : Option (List T)),
    r (rules A) x n o → r (.nonterminal A) x (n + 1) o) ∧
  (∀ (e₁ e₂ : Expr T N) (p q y : List T) (n₁ n₂ : Nat),
    r e₁ (p ++ q ++ y) n₁ (some p) → r e₂ (q ++ y) n₂ (some q) →
      r (.seq e₁ e₂) (p ++ q ++ y) (n₁ + n₂ + 1) (some (p ++ q))) ∧
  (∀ (e₁ e₂ : Expr T N) (x : List T) (n : Nat),
    r e₁ x n none → r (.seq e₁ e₂) x (n + 1) none) ∧
  (∀ (e₁ e₂ : Expr T N) (p y : List T) (n₁ n₂ : Nat),
    r e₁ (p ++ y) n₁ (some p) → r e₂ y n₂ none →
      r (.seq e₁ e₂) (p ++ y) (n₁ + n₂ + 1) none) ∧
  (∀ (e₁ e₂ : Expr T N) (p y : List T) (n : Nat),
    r e₁ (p ++ y) n (some p) → r (.choice e₁ e₂) (p ++ y) (n + 1) (some p)) ∧
  (∀ (e₁ e₂ : Expr T N) (x : List T) (n₁ n₂ : Nat) (o : Option (List T)),
    r e₁ x n₁ none → r e₂ x n₂ o → r (.choice e₁ e₂) x (n₁ + n₂ + 1) o) ∧
  (∀ (e : Expr T N) (p q y : List T) (n₁ n₂ : Nat),
    r e (p ++ q ++ y) n₁ (some p) → r (.star e) (q ++ y) n₂ (some q) →
      r (.star e) (p ++ q ++ y) (n₁ + n₂ + 1) (some (p ++ q))) ∧
  (∀ (e : Expr T N) (x : List T) (n : Nat),
    r e x n none → r (.star e) x (n + 1) (some [])) ∧
  (∀ (e : Expr T N) (p y : List T) (n : Nat),
    r e (p ++ y) n (some p) → r (.not e) (p ++ y) (n + 1) none) ∧
  (∀ (e : Expr T N) (x : List T) (n : Nat),
    r e x n none → r (.not e) x (n + 1) (some []))

/-- **Parsing expression grammars.** For any finite terminal alphabet and grammar
`g = (g.NT, T, g.rules, g.start)`, the interpretation is the least relation closed
under all thirteen rules, and successful outcomes consume prefixes. `Expr` gives
exactly the seven expression forms, with disjoint terminal and nonterminal tags;
`Grammar` supplies both finite alphabets, the rule function, and the start expression.
Matching, failure, handling, completeness, and the recognized language have the
characterizations below; acceptance does not require consuming the whole input.
The and-predicate, optional expression, and positive repetition expand into core
syntax, and any listing of all terminals gives the any-terminal expression.
For an empty terminal alphabet, `terminalChoice [] = !ε` is the existing library's
nullary-choice convention, which Ford does not specify.
Source: Bryan Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic
Foundation*, POPL 2004, §§3.1–3.4, <https://bford.info/pub/lang/peg.pdf>. -/
theorem_wanted parsingExpressionGrammars (T : Type*) [Finite T] (g : Grammar T) :
  IsLeast {r : Expr T g.NT → List T → Nat → Option (List T) → Prop |
    ClosedUnderRules g.rules r} (Evaluates g.rules) ∧
  (∀ (e : Expr T g.NT) (x : List T) (n : Nat) (p : List T),
    Evaluates g.rules e x n (some p) → ∃ y : List T, x = p ++ y) ∧
  (∀ (e : Expr T g.NT) (x : List T),
    Matches g.rules e x ↔ ∃ (n : Nat) (p : List T),
      Evaluates g.rules e x n (some p)) ∧
  (∀ (e : Expr T g.NT) (x : List T),
    Fails g.rules e x ↔ ∃ n : Nat, Evaluates g.rules e x n none) ∧
  (∀ (e : Expr T g.NT) (x : List T),
    Handles g.rules e x ↔ Matches g.rules e x ∨ Fails g.rules e x) ∧
  (g.Complete ↔ ∀ x : List T, Handles g.rules g.start x) ∧
  (∀ x : List T, x ∈ g.language ↔ ∃ (n : Nat) (p : List T),
    Evaluates g.rules g.start x n (some p)) ∧
  (∀ L : Language T, IsParsingExpressionLanguage L ↔
    ∃ g' : Grammar T, ∀ x : List T, x ∈ L ↔ ∃ (n : Nat) (p : List T),
      Evaluates g'.rules g'.start x n (some p)) ∧
  (∀ e : Expr T g.NT, pegAnd(e) = .not (.not e)) ∧
  (∀ e : Expr T g.NT, pegOptional(e) = .choice e .epsilon) ∧
  (∀ e : Expr T g.NT, pegPlus(e) = .seq e (.star e)) ∧
  (∀ letters : List T, letters.Nodup → (∀ a : T, a ∈ letters) →
    (∀ (a : T) (x : List T), ∃ n : Nat,
      Evaluates g.rules (Expr.terminalChoice letters) (a :: x) n (some [a])) ∧
    (∃ n : Nat, Evaluates g.rules (Expr.terminalChoice letters) [] n none))

end Cslib.PEG
