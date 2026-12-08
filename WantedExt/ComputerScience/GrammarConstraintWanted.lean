/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.CSP.GrammarConstraint
public import CSLibExt.Computability.Languages.ContextFree.Yields
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Option

/-!
# GRAMMAR and REGULAR constraints

The existing constraint API uses `Fin n` for distinct positions, `List.ofFn` for the ordered
assignment word, and finite domains. The partial automata below reject undefined runs.
Their transition tables are finite and exact; this supplies the finite-transition assumption
needed for a finite grammar without requiring the whole terminal type to be finite.
-/

public section

namespace Cslib.Algorithms.Lean.GrammarConstraint

/-- An automaton with a partial deterministic transition function. Finiteness of its states
is required in `grammar_regular_constraints`. -/
structure PartialDFA (α : Type*) (σ : Type) where
  step : σ → α → Option σ
  start : σ
  accept : Set σ

/-- Run a partial automaton from a state; an undefined transition rejects the entire run. -/
def PartialDFA.evalFrom {α : Type*} {σ : Type} (M : PartialDFA α σ) (q : σ)
    (w : List α) : Option σ :=
  w.foldl (fun state a => state.bind (fun q' => M.step q' a)) (some q)

/-- The words whose defined run ends in an accepting state. -/
def PartialDFA.accepts {α : Type*} {σ : Type} (M : PartialDFA α σ) : Language α :=
  {w | ∃ q ∈ M.accept, M.evalFrom M.start w = some q}

/-- Complete a partial automaton with the fresh, nonaccepting sink `none`. -/
def PartialDFA.complete {α : Type*} {σ : Type} (M : PartialDFA α σ) : DFA α (Option σ) where
  step state a := state.bind (fun q => M.step q a)
  start := some M.start
  accept := Option.some '' M.accept

/-- Strict right-linearity: every production is `A → aB` or `A → a`. -/
def IsStrictRightLinear {α : Type*} (G : ContextFreeGrammar α) : Prop :=
  ∀ r ∈ G.rules,
    (∃ a B, r.output = [Symbol.terminal a, Symbol.nonterminal B]) ∨
      (∃ a, r.output = [Symbol.terminal a])

/-- Number of productions, the size convention used by Quimper and Walsh for CNF grammars. -/
def productionCount {α : Type*} (G : ContextFreeGrammar α) : ℕ :=
  G.rules.card

/-- Sum of left- and right-hand-side lengths, the grammar size of Katsirelos et al.
for grammars without empty productions. Each left-hand side has length one. -/
def symbolSize {α : Type*} (G : ContextFreeGrammar α) : ℕ :=
  G.rules.sum fun r => 1 + r.output.length

/-- A continuing production for each table entry and a terminating production for each
entry whose destination accepts. Under an exact transition table these are the page's
epsilon-free regular grammar, with the original states as nonterminals. -/
noncomputable def PartialDFA.transitionGrammar {α : Type*} {σ : Type} (M : PartialDFA α σ)
    (transitions : Finset (σ × α × σ)) : ContextFreeGrammar α := by
  classical
  exact {
    NT := σ
    initial := M.start
    rules :=
      (transitions.image fun t =>
        (⟨t.1, [Symbol.terminal t.2.1, Symbol.nonterminal t.2.2]⟩ : ContextFreeRule α σ)) ∪
      ((transitions.filter fun t => t.2.2 ∈ M.accept).image fun t =>
        (⟨t.1, [Symbol.terminal t.2.1]⟩ : ContextFreeRule α σ)) }

/-- **GRAMMAR and REGULAR constraints.** For a sequence of distinct positions with
finite domains, GRAMMAR (also called CFG) accepts exactly the domain-respecting assignments
whose ordered word is yielded from the start symbol. Its satisfiability is nonemptiness of
the intersection with the domain-product language. On a nonempty scope this is equivalent to
existence of some supported value. Language membership uses
`Cslib.Language.mem_language_iff_yields`.

A finite-state partial DFA accepts exactly defined runs ending in accepting states, and
completion with one nonaccepting sink preserves its language and REGULAR assignments.
Strict right-linear grammars have no empty productions and do not generate the empty word.
For an exact finite table of defined transitions, the transition grammar generates exactly
the nonempty accepted words and preserves satisfaction and support on every nonempty scope.
It has at most twice as many productions and at most five times as many grammar symbols as
defined transitions. The finite-table hypothesis makes explicit the finiteness needed for
the sources' size bounds; the two grammar size conventions remain distinct.

Sources: Quimper and Walsh, *Decomposing global grammar constraints*, CP 2007, §2,
pp. 591–592, doi:10.1007/978-3-540-74970-7_42; Katsirelos, Maneth, Narodytska and Walsh,
*Restricted global grammar constraints*, CP 2009, §§2–3, Definition 1 and Proposition 1,
doi:10.1007/978-3-642-04244-7_40, https://arxiv.org/abs/0906.5233v1; van Hoeve and Katriel,
*Global constraints*, Handbook of Constraint Programming (2006), author-copy §7.2.7,
Definition 3, doi:10.1016/S1574-6526(06)80010-6. -/
theorem_wanted grammar_regular_constraints {α : Type*} {σ : Type} [Finite σ]
    (M : PartialDFA α σ) (transitions : Finset (σ × α × σ))
    (htransitions : ∀ q a q', (q, a, q') ∈ transitions ↔ M.step q a = some q') :
    (∀ (G : ContextFreeGrammar α) (n : ℕ) (domains : Fin n → Finset α),
      (∀ x, GrammarSatisfies G domains x ↔
        Cslib.Language.Yields G [Symbol.nonterminal G.initial] (List.ofFn x) ∧
          ∀ i, x i ∈ domains i) ∧
      ((∃ x, GrammarSatisfies G domains x) ↔
        Set.Nonempty (G.language ⊓ domainProduct domains)) ∧
      (0 < n → (Set.Nonempty (G.language ⊓ domainProduct domains) ↔
        ∃ i a, GrammarSupports G domains i a))) ∧
    M.complete.accepts = M.accepts ∧
    (∀ (n : ℕ) (domains : Fin n → Finset α) (x : Fin n → α),
      RegularSatisfies M.complete domains x ↔
        (∃ q ∈ M.accept, M.evalFrom M.start (List.ofFn x) = some q) ∧
          ∀ i, x i ∈ domains i) ∧
    (∀ G : ContextFreeGrammar α, IsStrictRightLinear G →
      (∀ r ∈ G.rules, r.output ≠ []) ∧ ([] : List α) ∉ G.language) ∧
    IsStrictRightLinear (M.transitionGrammar transitions) ∧
    productionCount (M.transitionGrammar transitions) ≤ 2 * transitions.card ∧
    symbolSize (M.transitionGrammar transitions) ≤ 5 * transitions.card ∧
    (∀ w, w ∈ (M.transitionGrammar transitions).language ↔
      w ≠ [] ∧ w ∈ M.accepts) ∧
    (∀ (n : ℕ), 0 < n → ∀ (domains : Fin n → Finset α),
      (∀ x, GrammarSatisfies (M.transitionGrammar transitions) domains x ↔
        RegularSatisfies M.complete domains x) ∧
      ∀ i a, GrammarSupports (M.transitionGrammar transitions) domains i a ↔
        RegularSupports M.complete domains i a)

end Cslib.Algorithms.Lean.GrammarConstraint
