/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.PEG.Language
public import Mathlib.Order.Bounds.Defs
import all CSLibExt.Computability.Languages.PEG.Language

/-!
# Parsing expression grammars

The syntax and grammar data are `Cslib.PEG.Expr` and `Cslib.PEG.Grammar`. The theorem
characterizes their existing interpretation by closure and leastness,
and includes matching, failure, completeness, languages, and the derived syntax.

## References

* Bryan Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic
  Foundation*, POPL 2004, §§3.1–3.4, <https://bford.info/pub/lang/peg.pdf>.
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

private theorem evaluates_closed {T N : Type*} (rules : N → Expr T N) :
    ClosedUnderRules rules (Evaluates rules) := by
  exact ⟨Evaluates.epsilon, Evaluates.terminalSuccess,
    fun _ _ h => Evaluates.terminalFailure h,
    fun _ _ _ _ h => Evaluates.nonterminal h,
    fun _ _ _ _ _ _ _ h₁ h₂ => Evaluates.seqSuccess h₁ h₂,
    fun _ _ _ _ h => Evaluates.seqLeftFailure h,
    fun _ _ _ _ _ _ h₁ h₂ => Evaluates.seqRightFailure h₁ h₂,
    fun _ _ _ _ _ h => Evaluates.choiceLeft h,
    fun _ _ _ _ _ _ h₁ h₂ => Evaluates.choiceRight h₁ h₂,
    fun _ _ _ _ _ _ h₁ h₂ => Evaluates.starContinue h₁ h₂,
    fun _ _ _ h => Evaluates.starStop h,
    fun _ _ _ _ h => Evaluates.notFailure h,
    fun _ _ _ h => Evaluates.notSuccess h⟩

private theorem evaluates_least {T N : Type*} (rules : N → Expr T N)
    (r : Expr T N → List T → Nat → Option (List T) → Prop)
    (hr : ClosedUnderRules rules r) : Evaluates rules ≤ r := by
  rcases hr with ⟨hε, ht, hf, hn, hss, hsl, hsr, hcl, hcr, hsc, hst, hnf, hns⟩
  intro e x n o h
  induction h with
  | epsilon x => exact hε x
  | terminalSuccess a x => exact ht a x
  | terminalFailure h => exact hf _ _ h
  | nonterminal h ih => exact hn _ _ _ _ ih
  | seqSuccess h₁ h₂ ih₁ ih₂ => exact hss _ _ _ _ _ _ _ ih₁ ih₂
  | seqLeftFailure h ih => exact hsl _ _ _ _ ih
  | seqRightFailure h₁ h₂ ih₁ ih₂ => exact hsr _ _ _ _ _ _ ih₁ ih₂
  | choiceLeft h ih => exact hcl _ _ _ _ _ ih
  | choiceRight h₁ h₂ ih₁ ih₂ => exact hcr _ _ _ _ _ _ ih₁ ih₂
  | starContinue h₁ h₂ ih₁ ih₂ => exact hsc _ _ _ _ _ _ ih₁ ih₂
  | starStop h ih => exact hst _ _ _ ih
  | notFailure h ih => exact hnf _ _ _ _ ih
  | notSuccess h ih => exact hns _ _ _ ih

private theorem evaluates_prefix {T N : Type*} {rules : N → Expr T N}
    {e : Expr T N} {x : List T} {n : Nat} {o : Option (List T)}
    (h : Evaluates rules e x n o) :
    ∀ p : List T, o = some p → ∃ y : List T, x = p ++ y := by
  induction h with
  | epsilon x =>
    intro p hp
    cases hp
    exact ⟨x, rfl⟩
  | terminalSuccess a x =>
    intro p hp
    cases hp
    exact ⟨x, rfl⟩
  | terminalFailure h => intro p hp; cases hp
  | nonterminal h ih => exact ih
  | seqSuccess =>
    intro p hp
    cases hp
    exact ⟨_, rfl⟩
  | seqLeftFailure => intro p hp; cases hp
  | seqRightFailure => intro p hp; cases hp
  | choiceLeft =>
    intro p hp
    cases hp
    exact ⟨_, rfl⟩
  | choiceRight h₁ h₂ ih₁ ih₂ => exact ih₂
  | starContinue =>
    intro p hp
    cases hp
    exact ⟨_, rfl⟩
  | starStop =>
    intro p hp
    cases hp
    exact ⟨_, rfl⟩
  | notFailure => intro p hp; cases hp
  | notSuccess =>
    intro p hp
    cases hp
    exact ⟨_, rfl⟩

/-- **The thirteen parsing rules generate the evaluation relation of a parsing expression grammar.**
For a finite terminal alphabet, let a grammar have a finite nonterminal alphabet, a rule
expression for each nonterminal, and a start expression. The seven core expression forms are
empty, terminal, nonterminal, sequence, prioritized choice, repetition, and the not-predicate;
terminal and nonterminal occurrences have distinct tags. Evaluation is the least relation closed
under the thirteen step-counted rules. Whenever evaluation succeeds, its output is a prefix of
its input.

An expression matches an input iff some evaluation succeeds, and fails on it iff some evaluation
explicitly fails. It handles the input iff it matches or fails. The grammar is complete iff its
start handles every input. A word belongs to its language iff some evaluation of the start on
that word succeeds; the consumed prefix need not be the whole word. A language over the terminal
alphabet is a parsing expression language iff there is a grammar over that alphabet for which a
word belongs to the language exactly when some evaluation of its start on that word succeeds.

For each expression $e$, the and-predicate is $!(!e)$, the optional expression is the prioritized
choice of $e$ and the empty expression, and positive repetition is the sequence of $e$ and $e^*$.
For any duplicate-free list containing every terminal, its ordered choice has an evaluation
consuming just the first terminal of each nonempty input and a failing evaluation on empty input.
The empty list denotes the negation of the empty expression, a convention Ford does not specify.

Source: Bryan Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*,
POPL 2004, §§3.1–3.4, <https://bford.info/pub/lang/peg.pdf>. -/
public theorem parsingExpressionGrammars (T : Type*) [Finite T] (g : Grammar T) :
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
    := by
  refine ⟨⟨evaluates_closed g.rules, fun r hr => evaluates_least g.rules r hr⟩,
    ?_, (fun _ _ => Iff.rfl), (fun _ _ => Iff.rfl), (fun _ _ => Iff.rfl),
    Iff.rfl, (fun _ => Grammar.mem_language_iff), ?_,
    (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), ?_⟩
  · intro e x n p h
    exact evaluates_prefix h p rfl
  · intro L
    constructor
    · rintro ⟨g', rfl⟩
      exact ⟨g', fun x => Grammar.mem_language_iff⟩
    · rintro ⟨g', h⟩
      exact ⟨g', Set.ext fun x => Grammar.mem_language_iff.trans (h x).symm⟩
  · intro letters _ hall
    exact ⟨fun a x => Expr.terminalChoice_success x (hall a),
      Expr.terminalChoice_failure [] (fun _ _ => by simp)⟩

end Cslib.PEG
