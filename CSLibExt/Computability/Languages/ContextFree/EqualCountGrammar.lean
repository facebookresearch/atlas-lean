/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.VisiblyPushdown
import CSLibExt.Computability.Languages.ContextFree.Basic

/-!
# A grammar for binary words with equal letter counts

## References

* Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 5, “Context-Free Languages
  and Grammars”, §5.3.1, Lemma 5.3 (pp. 5–6), and §5.4, equal-count examples (pp. 7–8).
-/

@[expose] public section

namespace Cslib.Language

open Cslib.Automata.VisiblyPushdown (equalLetterCounts)

local notation "S" => (Symbol.nonterminal () : Symbol Bool Unit)

/-- **Equal-count binary grammar.** Over the alphabet $\{0,1\}$ (with $0$ represented by
`false` and $1$ by `true`), the sole nonterminal and start symbol is $S$, and the productions
are $S \to \varepsilon \mid SS \mid 0S1 \mid 1S0$.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, 28 December 2018 compilation, Lecture 5, §5.3.1, p. 5 (PDF p. 86), gives these
four productions with one variable. Here the terminal alphabet is `Bool` and `Unit` supplies
the single variable. -/
abbrev equalCountGrammar : ContextFreeGrammar Bool where
  NT := Unit
  initial := ()
  rules := {⟨(), []⟩, ⟨(), [S, S]⟩,
    ⟨(), [.terminal false, S, .terminal true]⟩, ⟨(), [.terminal true, S, .terminal false]⟩}

private theorem equalCountGrammar_sound : equalCountGrammar.language ≤ equalLetterCounts := by
  apply language_le_of_valuation (V := fun _ => equalLetterCounts)
  intro r hr w hw
  simp only [equalCountGrammar, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [evalForm_nil, evalForm_cons, evalSymbol_nonterminal, evalSymbol_terminal,
      mul_one] at hw
  · obtain rfl : w = [] := hw
    rfl
  · obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hw
    simpa [equalLetterCounts, List.count_append] using congrArg₂ Nat.add hx hy
  · obtain ⟨_, rfl, v, hv, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨u, hu, _, rfl, rfl⟩ := Language.mem_mul.mp hv
    change u.count false = u.count true at hu
    simpa [equalLetterCounts] using hu
  · obtain ⟨_, rfl, v, hv, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨u, hu, _, rfl, rfl⟩ := Language.mem_mul.mp hv
    change u.count false = u.count true at hu
    simpa [equalLetterCounts] using hu

private theorem derive_rule {rhs : List (Symbol Bool Unit)}
    (hr : (⟨(), rhs⟩ : ContextFreeRule Bool Unit) ∈ equalCountGrammar.rules) :
    equalCountGrammar.Derives [S] rhs :=
  ContextFreeGrammar.Produces.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩

private theorem mem_append {u v : List Bool}
    (hu : u ∈ equalCountGrammar.language) (hv : v ∈ equalCountGrammar.language) :
    u ++ v ∈ equalCountGrammar.language := by
  rw [ContextFreeGrammar.mem_language_iff] at hu hv ⊢
  rw [List.map_append]
  exact (derive_rule (rhs := [S, S]) (by decide)).trans (derives_append hu hv)

private theorem mem_wrap (b : Bool) {u : List Bool} (hu : u ∈ equalCountGrammar.language) :
    b :: (u ++ [!b]) ∈ equalCountGrammar.language := by
  rw [ContextFreeGrammar.mem_language_iff] at hu ⊢
  apply (derive_rule (rhs := [.terminal b, S, .terminal (!b)]) (by cases b <;> decide)).trans
  simpa using (hu.append_right [.terminal (!b)]).append_left [.terminal b]

-- Just before the excess of the opposite bit first becomes positive, the counts are equal.
private theorem exists_balanced_split (b : Bool) (w : List Bool) (h : w.count b < w.count (!b)) :
    ∃ u v : List Bool, w = u ++ (!b) :: v ∧ u.count false = u.count true := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton w a ih =>
    by_cases h' : w.count b < w.count (!b)
    · obtain ⟨u, v, rfl, hu⟩ := ih h'
      exact ⟨u, v ++ [a], by simp [List.append_assoc], hu⟩
    · have ha : a = !b := by cases a <;> cases b <;> simp_all <;> omega
      subst a
      exact ⟨w, [], rfl, by cases b <;> simp_all <;> omega⟩

private theorem equalCountGrammar_complete (w : List Bool) (hw : w.count false = w.count true) :
    w ∈ equalCountGrammar.language := by
  cases w with
  | nil => exact derive_rule (rhs := []) (by decide)
  | cons b w =>
    have hlt : w.count b < w.count (!b) := by cases b <;> simp_all; omega
    obtain ⟨u, v, rfl, hu⟩ := exists_balanced_split b w hlt
    have hv : v.count false = v.count true := by
      cases b <;> simp_all <;> omega
    simpa [List.append_assoc] using mem_append (mem_wrap b (equalCountGrammar_complete u hu))
      (equalCountGrammar_complete v hv)
termination_by w.length
decreasing_by all_goals subst_vars; simp +arith

/-- **Language of the equal-count binary grammar.** The grammar with start symbol $S$ and
productions $S \to \varepsilon \mid SS \mid 0S1 \mid 1S0$ generates exactly the finite words
over $\{0,1\}$ in which $0$ and $1$ occur equally often, including the empty word.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, 28 December 2018 compilation, Lecture 5, §5.3.1, Lemma 5.3, p. 6, proves the
inclusion from derivability to equal counts. Section 5.4, pp. 7–8, gives the characterization
for these four rules. Lean proves soundness by checking a language invariant for each rule;
for the converse it uses the first balanced prefix, as in the next grammar example on p. 8. -/
theorem equalCountGrammar_language : equalCountGrammar.language = equalLetterCounts :=
  le_antisymm equalCountGrammar_sound (fun w hw => equalCountGrammar_complete w hw)

end Cslib.Language
