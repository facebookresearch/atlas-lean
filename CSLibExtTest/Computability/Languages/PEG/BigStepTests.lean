/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.PEG.Language

/-! # Regression tests for parsing expression grammars -/

namespace Cslib.PEG

open scoped Cslib.PEG

private def noRules : Empty → Expr (Fin 3) Empty := Empty.elim

-- Empty and terminal expressions each take one step, even on empty input.
example : Evaluates noRules .epsilon [] 1 (some []) := Evaluates.epsilon []
example : Evaluates noRules (.terminal 0) [] 1 none := Evaluates.terminalFailure (by decide)

-- On 012, the second terminal sees 12, not the original input; the 2 is left over.
example : Evaluates noRules (.seq (.terminal 0) (.terminal 1)) [0, 1, 2] 3 (some [0, 1]) :=
  Evaluates.seqSuccess (p := [0]) (q := [1]) (y := [2])
    (Evaluates.terminalSuccess 0 [1, 2]) (Evaluates.terminalSuccess 1 [2])

-- A left failure prevents even a looping right operand from taking a step.
example : Evaluates noRules (.seq (.terminal 0) (.star .epsilon)) [2] 2 none :=
  Evaluates.seqLeftFailure (Evaluates.terminalFailure (by decide))

-- On 02, the left tries both 0 and 1. The right retries 0 on the original input.
example : Evaluates noRules (.choice (.seq (.terminal 0) (.terminal 1)) (.terminal 0))
    [0, 2] 5 (some [0]) :=
  Evaluates.choiceRight
    (Evaluates.seqRightFailure (p := [0]) (y := [2]) (Evaluates.terminalSuccess 0 [2])
      (Evaluates.terminalFailure (by decide))) (Evaluates.terminalSuccess 0 [2])

-- On 01, the left consumes only 0; the right would consume 01, but is not evaluated.
example : Evaluates noRules (.choice (.terminal 0) (.seq (.terminal 0) (.terminal 1)))
    [0, 1] 2 (some [0]) :=
  Evaluates.choiceLeft (p := [0]) (y := [1]) (Evaluates.terminalSuccess 0 [1])

private theorem terminal_outcome {a : Fin 3} {x : List (Fin 3)} {n : Nat}
    {o : Option (List (Fin 3))} (h : Evaluates noRules (.terminal a) x n o) :
    o = some [a] ∨ (x.head? ≠ some a ∧ o = none) := by
  cases h with
  | terminalSuccess => exact Or.inl rfl
  | terminalFailure h => exact Or.inr ⟨h, rfl⟩

private theorem choice_starts_with_zero {x : List (Fin 3)} {n : Nat} {o : Option (List (Fin 3))}
    (h : Evaluates noRules (.choice (.terminal 0) (.seq (.terminal 0) (.terminal 1))) x n o)
    (hx : x.head? = some 0) : o = some [0] := by
  cases h with
  | choiceLeft h =>
    rcases terminal_outcome h with h | ⟨hne, _⟩
    · exact h
    · exact (hne hx).elim
  | choiceRight h _ =>
    rcases terminal_outcome h with h | ⟨hne, _⟩
    · cases h
    · exact (hne hx).elim

example (n : Nat) :
    ¬ Evaluates noRules (.choice (.terminal 0) (.seq (.terminal 0) (.terminal 1)))
      [0, 1] n (some [0, 1]) := by
  intro h
  have ho := choice_starts_with_zero h rfl
  cases ho

-- Two successful iterations and the final failing one give a cost of 6, not 4.
example : Evaluates noRules (.star (.terminal 0)) [0, 0, 2] 6 (some [0, 0]) :=
  Evaluates.starContinue (p := [0]) (q := [0]) (y := [2]) (Evaluates.terminalSuccess 0 [0, 2])
    (Evaluates.starContinue (p := [0]) (q := []) (y := [2]) (Evaluates.terminalSuccess 0 [2])
      (Evaluates.starStop (Evaluates.terminalFailure (by decide))))

example : Evaluates noRules (.not (.terminal 0)) [1] 2 (some []) :=
  Evaluates.notSuccess (Evaluates.terminalFailure (by decide))

example : Evaluates noRules (.not (.terminal 0)) [0, 1] 2 none :=
  Evaluates.notFailure (p := [0]) (y := [1]) (Evaluates.terminalSuccess 0 [1])

-- Check that the derived operators have the expected costs and consumption.
example : Evaluates noRules (pegAnd(.terminal 0)) [0, 1] 3 (some []) :=
  Evaluates.notSuccess (Evaluates.notFailure (p := [0]) (y := [1])
    (Evaluates.terminalSuccess 0 [1]))

example : Evaluates noRules (pegOptional(.terminal 0)) [1] 3 (some []) :=
  Evaluates.choiceRight (Evaluates.terminalFailure (by decide)) (Evaluates.epsilon [1])

example : Evaluates noRules (pegPlus(.terminal 0)) [0, 1] 4 (some [0]) :=
  Evaluates.seqSuccess (p := [0]) (q := []) (y := [1]) (Evaluates.terminalSuccess 0 [1])
    (Evaluates.starStop (Evaluates.terminalFailure (by decide)))

example : ∃ n, Evaluates noRules (Expr.terminalChoice [0, 1, 2]) [2, 1] n (some [2]) :=
  Expr.terminalChoice_success [1] (by decide)

example : ∃ n, Evaluates noRules (Expr.terminalChoice [0, 1, 2]) [] n none :=
  Expr.terminalChoice_failure [] (by simp)

example : ∃ n, Evaluates noRules (Expr.terminalChoice []) [] n none :=
  Expr.terminalChoice_failure [] (by simp)

-- The stop rule is impossible for ε, and continuing would require a smaller derivation.
private theorem epsilon_star_no_eval {T N : Type*} {rules : N → Expr T N} {e : Expr T N}
    {x : List T} {n : Nat} {o : Option (List T)} (h : Evaluates rules e x n o) :
    e = .star .epsilon → False := by
  induction h <;> intro he <;> cases he
  case starContinue ih => exact ih rfl
  case starStop h _ => cases h

example (n : Nat) (o : Option (List (Fin 3))) :
    ¬ Evaluates noRules (.star .epsilon) [] n o :=
  fun h ↦ epsilon_star_no_eval h rfl

private def tokenGrammar : Grammar (Fin 3) where
  NT := Unit
  rules _ := .terminal 0
  start := .nonterminal ()

-- A nonterminal adds one step. Accept the input even though it leaves a suffix.
example : [0, 1] ∈ tokenGrammar.language := by
  exact Grammar.mem_language_iff.mpr ⟨2, [0], Evaluates.nonterminal (Evaluates.terminalSuccess 0 [1])⟩

example : [] ∉ tokenGrammar.language := by
  intro h
  obtain ⟨_, _, he⟩ := Grammar.mem_language_iff.mp h
  cases he with
  | nonterminal he => cases he

-- A complete PEG may fail on some inputs: a terminal has a result on every word.
example : tokenGrammar.Complete := by
  apply Grammar.complete_iff.mpr
  intro x
  by_cases hx : x.head? = some 0
  · cases x with
    | nil => cases hx
    | cons a t =>
      have ha : a = 0 := Option.some.inj hx
      subst a
      exact ⟨2, some [0], Evaluates.nonterminal (Evaluates.terminalSuccess 0 t)⟩
  · exact ⟨2, none, Evaluates.nonterminal (Evaluates.terminalFailure hx)⟩

private def loopingGrammar : Grammar (Fin 3) where
  NT := Empty
  rules := noRules
  start := .star .epsilon

-- Having no derivation is not an explicit failure and does not make a PEG complete.
example : ¬ loopingGrammar.Complete := by
  intro h
  obtain ⟨_, _, he⟩ := Grammar.complete_iff.mp h []
  exact epsilon_star_no_eval he rfl

example : IsParsingExpressionLanguage tokenGrammar.language :=
  tokenGrammar.isParsingExpressionLanguage_language

end Cslib.PEG
