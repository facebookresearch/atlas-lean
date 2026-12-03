/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.CSP.GrammarConstraint
import CSLibExt.Computability.Languages.ContextFree.Yields
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the GRAMMAR and REGULAR constraints

The grammar `S → false S true | false true` tests rewriting as well as positional order.
A DFA for the two-letter word `false true` tests the corresponding REGULAR relation. The
empty scope is tested separately from a nonempty scope with an empty domain.
-/

namespace Cslib.Algorithms.Lean.GrammarConstraint

open Cslib.Language (Yields mem_language_iff_yields)

private def wrapRule : ContextFreeRule Bool Unit :=
  ⟨(), [.terminal false, .nonterminal (), .terminal true]⟩

private def pairRule : ContextFreeRule Bool Unit :=
  ⟨(), [.terminal false, .terminal true]⟩

private abbrev pairGrammar : ContextFreeGrammar Bool := ⟨Unit, (), {wrapRule, pairRule}⟩

private theorem pairRule_mem : pairRule ∈ pairGrammar.rules := by
  change pairRule ∈ ({wrapRule, pairRule} : Finset (ContextFreeRule Bool Unit))
  decide

private theorem wrapRule_mem : wrapRule ∈ pairGrammar.rules := by
  change wrapRule ∈ ({wrapRule, pairRule} : Finset (ContextFreeRule Bool Unit))
  decide

private def pair : Fin 2 → Bool := ![false, true]

private def reversedPair : Fin 2 → Bool := ![true, false]

private def pairDomains : Fin 2 → Finset Bool := fun i => {pair i}

private def reversedDomains : Fin 2 → Finset Bool := fun i => {reversedPair i}

private theorem pair_mem_grammar : [false, true] ∈ pairGrammar.language := by
  apply (ContextFreeGrammar.mem_language_iff _ _).mpr
  exact ContextFreeGrammar.Produces.single
    ⟨pairRule, pairRule_mem, ContextFreeRule.Rewrites.input_output⟩

private theorem pairGrammar_starts_false {w : List Bool} (hw : w ∈ pairGrammar.language) :
    ∃ rest, w = false :: rest := by
  have h := mem_language_iff_yields.mp hw
  cases h with
  | @nonterminal r hr _ _ _ hout hrest =>
    change r ∈ ({wrapRule, pairRule} : Finset (ContextFreeRule Bool Unit)) at hr
    rw [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with h | h <;> subst r <;> cases hout <;> exact ⟨_, rfl⟩

-- A genuine second rewrite is needed for `false false true true`.
example : GrammarSatisfies pairGrammar (fun _ : Fin 4 => Finset.univ) ![false, false, true, true] := by
  refine ⟨(ContextFreeGrammar.mem_language_iff _ _).mpr ?_, by simp⟩
  have hwrap : pairGrammar.Produces [.nonterminal ()]
      [.terminal false, .nonterminal (), .terminal true] :=
    ⟨wrapRule, wrapRule_mem, ContextFreeRule.Rewrites.input_output⟩
  have hpair := (ContextFreeGrammar.mem_language_iff _ _).mp pair_mem_grammar
  exact hwrap.trans_derives ((hpair.append_left [.terminal false]).append_right [.terminal true])

example : GrammarSatisfies pairGrammar pairDomains pair :=
  ⟨pair_mem_grammar, by intro i; simp [pairDomains]⟩

example : GrammarSupports pairGrammar pairDomains 1 true :=
  ⟨pair, ⟨pair_mem_grammar, by intro i; simp [pairDomains]⟩, rfl⟩

example : Set.Nonempty (pairGrammar.language ⊓ domainProduct pairDomains) :=
  (grammar_inter_nonempty_iff_exists_support _ _ (by decide)).mpr
    ⟨1, true, pair, ⟨pair_mem_grammar, by intro i; simp [pairDomains]⟩, rfl⟩

-- The queried value is in its domain, but no accepted word starts with it.
example : ¬ GrammarSupports pairGrammar (fun _ : Fin 2 => Finset.univ) 0 true := by
  rintro ⟨x, ⟨hw, _⟩, hfirst⟩
  obtain ⟨rest, h⟩ := pairGrammar_starts_false hw
  simp only [List.ofFn_succ, List.cons.injEq] at h
  exact Bool.false_ne_true (h.1.symm.trans hfirst)

-- Membership of the word alone does not account for domains.
example : ¬ GrammarSatisfies pairGrammar reversedDomains pair := by
  intro h
  have hfirst := h.2 (0 : Fin 2)
  change false ∈ ({true} : Finset Bool) at hfirst
  exact (by decide : false ∉ ({true} : Finset Bool)) hfirst

-- Both languages are nonempty separately, but reversing the domains destroys feasibility.
example : ¬ Set.Nonempty (pairGrammar.language ⊓ domainProduct reversedDomains) := by
  rw [← grammar_exists_satisfies_iff_inter_nonempty]
  rintro ⟨x, hx⟩
  have hfirst := Finset.mem_singleton.mp (hx.2 (0 : Fin 2))
  obtain ⟨rest, h⟩ := pairGrammar_starts_false hx.1
  simp only [List.ofFn_succ, List.cons.injEq] at h
  exact Bool.false_ne_true (h.1.symm.trans hfirst)

private def pairDFA : DFA Bool (Fin 4) where
  step q a := if q = 0 ∧ a = false then 1 else if q = 1 ∧ a = true then 2 else 3
  start := 0
  accept := {2}

example : RegularSatisfies pairDFA pairDomains pair := by
  refine ⟨?_, by intro i; simp [pairDomains]⟩
  change pairDFA.eval [false, true] = 2
  decide

example : RegularSupports pairDFA pairDomains 0 false := by
  refine ⟨pair, ⟨?_, by intro i; simp [pairDomains]⟩, rfl⟩
  change pairDFA.eval [false, true] = 2
  decide

example : ¬ RegularSatisfies pairDFA reversedDomains reversedPair := by
  intro h
  have hw := h.1
  change pairDFA.eval [true, false] = 2 at hw
  exact (by decide : pairDFA.eval [true, false] ≠ 2) hw

example : ¬ ∃ x, RegularSatisfies pairDFA ![({false} : Finset Bool), ∅] x := by
  rintro ⟨x, hx⟩
  exact Finset.notMem_empty _ (hx.2 (1 : Fin 2))

private def epsilonRule : ContextFreeRule Bool Unit := ⟨(), []⟩

private def epsilonGrammar : ContextFreeGrammar Bool := ⟨Unit, (), {epsilonRule}⟩

-- This specializes the language theorem without using the finite-alphabet grammar conversion.
example (M : DFA ℕ (Fin 2)) (domains : Fin 1 → Finset ℕ) :
    Set.Nonempty (M.accepts ⊓ domainProduct domains) ↔ ∃ i a, RegularSupports M domains i a :=
  inter_nonempty_iff_exists_support M.accepts domains (by decide)

private def noDomains : Fin 0 → Finset Bool := Fin.elim0

-- Plain `simp` must work after Mathlib eliminates the empty-scope existential.
example {α : Type*} (L : Language α) (domains : Fin 0 → Finset α) :
    (∃ x, Satisfies L domains x) ↔ [] ∈ L := by
  simp

example : ∃ x, GrammarSatisfies epsilonGrammar noDomains x := by
  apply (exists_satisfies_zero_iff _ _).mpr
  have hr : epsilonRule ∈ epsilonGrammar.rules := by
    change epsilonRule ∈ ({epsilonRule} : Finset (ContextFreeRule Bool Unit))
    decide
  exact ContextFreeGrammar.Produces.single ⟨epsilonRule, hr, ContextFreeRule.Rewrites.input_output⟩

example : ¬ ∃ i a, GrammarSupports epsilonGrammar noDomains i a := by
  rintro ⟨i, _, _⟩
  exact i.elim0

example : ¬ ∃ x, RegularSatisfies pairDFA noDomains x := by
  change (¬ ∃ x, Satisfies pairDFA.accepts noDomains x)
  rw [exists_satisfies_zero_iff]
  change ¬ pairDFA.eval [] = 2
  decide

example : ∃ x, RegularSatisfies { pairDFA with accept := {pairDFA.start} } noDomains x := by
  refine ⟨Fin.elim0, ?_, fun i => i.elim0⟩
  rfl

end Cslib.Algorithms.Lean.GrammarConstraint
