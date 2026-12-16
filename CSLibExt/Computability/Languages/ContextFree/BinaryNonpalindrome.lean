/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Basic
import Mathlib.Data.List.Induction

/-!
# A grammar for binary nonpalindromes

Strip matching letters from both ends of a word. At the first mismatch, the remaining
middle word is unrestricted: this is where the grammar switches from $S$ to $Z$.

Source: Jeff Erickson, *Models of Computation* (Spring 2018), Lecture 5, §5.4,
second example, p. 7.
-/

@[expose] public section

namespace Cslib.Language

open Symbol

local notation "S" => true
local notation "Z" => false

/-- **Binary nonpalindrome grammar.** Over the alphabet $\{0,1\}$, the start symbol is $S$
and the productions are $S\to 0S0\mid 1S1\mid 0Z1\mid 1Z0$ and
$Z\to\varepsilon\mid 0Z\mid 1Z$. The terminal bits $0,1$ are represented by `false`,
`true`; as nonterminals, `true` represents $S$ and `false` represents $Z$.

Source: J. Erickson, [*Models of
Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf), Spring
2018 notes, last updated December 28, 2018, Lecture 5, §5.4, second example, p. 7. -/
def binaryNonpalindromeGrammar : ContextFreeGrammar Bool where
  NT := Bool
  initial := S
  rules := {⟨S, [terminal false, nonterminal S, terminal false]⟩,
            ⟨S, [terminal true, nonterminal S, terminal true]⟩,
            ⟨S, [terminal false, nonterminal Z, terminal true]⟩,
            ⟨S, [terminal true, nonterminal Z, terminal false]⟩,
            ⟨Z, []⟩, ⟨Z, [terminal false, nonterminal Z]⟩, ⟨Z, [terminal true, nonterminal Z]⟩}

-- Interpret S as the nonpalindromes, and Z as all words.
private def intended : Bool → Language Bool
  | true => {w | w.reverse ≠ w}
  | false => ⊤

private theorem outerRule_sound (a b : Bool) :
    evalForm intended [terminal a, nonterminal (if a = b then S else Z), terminal b] ≤
      intended S := by
  intro w hw
  simp only [evalForm_cons, evalForm_nil, mul_one, evalSymbol_terminal, evalSymbol_nonterminal]
    at hw
  obtain ⟨_, rfl, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩ := hw
  change (a :: (u ++ [b])).reverse ≠ a :: (u ++ [b])
  intro he
  have h : b = a ∧ u.reverse = u ∧ a = b := by simpa using he
  obtain ⟨rfl, hpal, _⟩ := h
  have hnon : u.reverse ≠ u := by simpa [intended] using hu
  exact hnon hpal

private theorem intended_isValuation : IsValuation binaryNonpalindromeGrammar intended := by
  unfold IsValuation binaryNonpalindromeGrammar
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact outerRule_sound false false
  · exact outerRule_sound true true
  · exact outerRule_sound false true
  · exact outerRule_sound true false
  all_goals exact le_top

private theorem derivesFromZ (w : List Bool) :
    binaryNonpalindromeGrammar.Derives [nonterminal Z] (w.map terminal) := by
  induction w with
  | nil =>
    exact ContextFreeGrammar.Produces.single ⟨⟨Z, []⟩, by unfold binaryNonpalindromeGrammar; decide,
      ContextFreeRule.Rewrites.input_output⟩
  | cons a w ih =>
    have step : binaryNonpalindromeGrammar.Produces [nonterminal Z] [terminal a, nonterminal Z] :=
      ⟨⟨Z, [terminal a, nonterminal Z]⟩, by unfold binaryNonpalindromeGrammar; cases a <;> decide,
        ContextFreeRule.Rewrites.input_output⟩
    exact step.trans_derives (ih.append_left [terminal a])

private theorem derivesFromS (w : List Bool) (hw : w.reverse ≠ w) :
    binaryNonpalindromeGrammar.Derives [nonterminal S] (w.map terminal) := by
  induction w using List.bidirectionalRecOn with
  | H0 => exact (hw rfl).elim
  | H1 a => exact (hw rfl).elim
  | Hn a u b ih =>
    let X := if a = b then S else Z
    have mid : binaryNonpalindromeGrammar.Derives [nonterminal X] (u.map terminal) := by
      by_cases hab : a = b
      · subst b
        simpa [X] using ih (fun h => hw (by simp [h]))
      · simpa [X, hab] using derivesFromZ u
    have step : binaryNonpalindromeGrammar.Produces [nonterminal S]
        [terminal a, nonterminal X, terminal b] :=
      ⟨⟨S, [terminal a, nonterminal X, terminal b]⟩,
        by unfold binaryNonpalindromeGrammar; dsimp [X]; cases a <;> cases b <;> decide,
        ContextFreeRule.Rewrites.input_output⟩
    apply step.trans_derives
    simpa using (mid.append_right [terminal b]).append_left [terminal a]

/-- **Correctness of the binary nonpalindrome grammar.** Let $G$ have start symbol $S$ and
productions $S\to 0S0\mid 1S1\mid 0Z1\mid 1Z0$ and $Z\to\varepsilon\mid 0Z\mid 1Z$.
For every finite binary word $w$, $w\in L(G)$ if and only if $w^R\ne w$, where $w^R$ is $w$
read backwards.

Source: J. Erickson, [*Models of
Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf), Spring
2018 notes, last updated December 28, 2018, Lecture 5, §5.4, second example, p. 7. -/
theorem mem_binaryNonpalindromeGrammar_language (w : List Bool) :
    w ∈ binaryNonpalindromeGrammar.language ↔ w.reverse ≠ w :=
  ⟨fun hw => language_le_of_valuation intended_isValuation hw, derivesFromS w⟩

end Cslib.Language
