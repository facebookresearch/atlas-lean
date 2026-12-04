/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.PDA.Basic
public import CSLibExt.Computability.Languages.ContextFree.Yields
public import Mathlib.Data.Finset.Union

/-!
# From context-free grammars to pushdown automata

The one-state PDA whose stack is a sentential form: popping a nonterminal
by an `ε`-transition pushes a production output, and popping a terminal
consumes the matching input letter. Its empty-stack computations from a
stack `u` on input `w` are exactly the `Yields` derivations of `w` from
`u`, so it accepts the grammar's language.

## Main results

* `Cslib.Language.ContextFreeGrammar.cfgPDA_accepts`: the simulating PDA accepts exactly the
  grammar's language.
* `Cslib.Language.ContextFreeGrammar.cfgPDA_finitelySupported`: the simulating PDA has finite
  support, as a standard pushdown automaton must.
* `Cslib.Language.IsContextFree.exists_pda_accepts`: every context-free
  language is accepted by some PDA.
* `Cslib.Language.IsContextFree.exists_finitely_supported_pda_accepts`: every context-free
  language is accepted by some finitely supported PDA.
-/

@[expose] public section

namespace Cslib.Language

open Automata

attribute [local instance] Classical.propDecidable

variable {T : Type*} {g : ContextFreeGrammar T}

/-- **Transitions of the grammar-simulating pushdown automaton.** Let $g$ be a context-free
grammar over an alphabet $T$. To the single state, an input option (a letter of $T$, or none for
an $\varepsilon$-transition) and a popped symbol of $g$ (a terminal or a nonterminal), this
assigns a finite set of pairs of the state and a list of symbols of $g$ to push. Popping a
nonterminal $A$ with no input gives, for each production of $g$ with left-hand side $A$, the pair
pushing its right-hand side. Popping a terminal $b$ while reading the letter $a$ gives the single
pair pushing nothing if $a = b$, and the empty set otherwise. Popping a nonterminal while reading
a letter, or a terminal with no input, gives the empty set. -/
noncomputable def cfgStep (g : ContextFreeGrammar T) :
    Unit → Option T → Symbol T g.NT → Finset (Unit × List (Symbol T g.NT))
  | _, none, .nonterminal A =>
      (g.rules.filter fun r => r.input = A).image fun r => ((), r.output)
  | _, some a, .terminal b => if a = b then {((), [])} else ∅
  | _, some _, .nonterminal _ => ∅
  | _, none, .terminal _ => ∅

/-- **The pushdown automaton simulating a context-free grammar.** For a context-free grammar $g$
over an alphabet $T$, this is the pushdown automaton with input alphabet $T$, a single state, the
terminals and nonterminals of $g$ as stack alphabet, and the initial nonterminal of $g$ as initial
stack symbol. Popping a nonterminal $A$ on an $\varepsilon$-transition, it may push the right-hand
side of any production of $g$ with left-hand side $A$ (whose first symbol becomes the new top);
popping a terminal $a$ while reading the input letter $a$, it pushes nothing. It has no other
transitions. -/
noncomputable def cfgPDA (g : ContextFreeGrammar T) :
    PDA T Unit (Symbol T g.NT) where
  step := cfgStep g
  start := ()
  startStack := .nonterminal g.initial

private theorem mem_cfgStep_nonterminal {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) :
    ((), r.output) ∈ cfgStep g () none (.nonterminal r.input) :=
  Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, rfl⟩, rfl⟩

private theorem mem_cfgStep_terminal (a : T) :
    ((), []) ∈ cfgStep g () (some a) (.terminal (N := g.NT) a) := by
  simp [cfgStep]

/-- Every yield is an emptying PDA computation from the corresponding
stack. -/
private theorem derives_cfgPDA_of_yields {u : List (Symbol T g.NT)} {w : List T}
    (h : Yields g u w) :
    (cfgPDA g).Derives ⟨(), w, u⟩ ⟨(), [], []⟩ := by
  induction h with
  | nil => rfl
  | terminal a _ ih =>
    exact Relation.ReflTransGen.head
      (PDA.Step.consume (M := cfgPDA g) (mem_cfgStep_terminal a)) ih
  | nonterminal hr _ _ ihout ihrest =>
    rename_i r₀ u₀ w₁ w₂ hout hrest
    have hstep : (cfgPDA g).Step
        (⟨(), w₁ ++ w₂, Symbol.nonterminal r₀.input :: u₀⟩ :
          PDA.Config T Unit (Symbol T g.NT))
        ⟨(), w₁ ++ w₂, r₀.output ++ u₀⟩ :=
      PDA.Step.epsilon (M := cfgPDA g) (mem_cfgStep_nonterminal hr)
    have hmid : (cfgPDA g).Derives ⟨(), w₁ ++ w₂, r₀.output ++ u₀⟩ ⟨(), w₂, u₀⟩ := by
      have h := ihout.append_input_stack w₂ u₀
      simpa using h
    exact ((Relation.ReflTransGen.single hstep).trans hmid).trans ihrest

/-- A transition of `cfgStep g` with no input pushes `p` on popping `γ` exactly when `γ` is the
left-hand side of some production of `g` whose right-hand side is `p`. -/
private theorem mem_cfgStep_none_iff {q q' : Unit} {γ : Symbol T g.NT}
    {p : List (Symbol T g.NT)} :
    (q', p) ∈ cfgStep g q none γ ↔ ∃ r ∈ g.rules, γ = .nonterminal r.input ∧ p = r.output := by
  cases γ <;> simp [cfgStep, eq_comm, and_assoc]

/-- A transition of `cfgStep g` reading the letter `a` pushes `p` on popping `γ` exactly when `γ`
is the terminal `a` and `p` is empty. -/
private theorem mem_cfgStep_some_iff {q q' : Unit} {a : T} {γ : Symbol T g.NT}
    {p : List (Symbol T g.NT)} :
    (q', p) ∈ cfgStep g q (some a) γ ↔ γ = .terminal a ∧ p = [] := by
  cases γ with
  | nonterminal A => simp [cfgStep]
  | terminal b => by_cases hab : a = b <;> simp [cfgStep, hab, eq_comm]

/-- Backward simulation: if the end configuration's stack yields its
remaining input, so does the start configuration's stack. -/
private theorem yields_of_derives_cfgPDA_aux :
    ∀ {c c' : PDA.Config T Unit (Symbol T g.NT)},
      (cfgPDA g).Derives c c' → Yields g c'.stack c'.input → Yields g c.stack c.input := by
  intro c c' h
  induction h with
  | refl => exact fun hy => hy
  | tail _ hstep ih =>
    intro hy
    apply ih
    cases hstep with
    | @epsilon q q' w γ s pushed hmem =>
      obtain ⟨r, hr, rfl, rfl⟩ := mem_cfgStep_none_iff.1 hmem
      obtain ⟨w₁, w₂, rfl, hout, hrest⟩ := Yields.append_inv hy
      exact Yields.nonterminal hr hout hrest
    | @consume q q' a w γ s pushed hmem =>
      obtain ⟨rfl, rfl⟩ := mem_cfgStep_some_iff.1 hmem
      simpa using Yields.terminal a hy

/-- Every emptying PDA computation is a yield. -/
private theorem yields_of_derives_cfgPDA {u : List (Symbol T g.NT)} {w : List T}
    (h : (cfgPDA g).Derives ⟨(), w, u⟩ ⟨(), [], []⟩) : Yields g u w :=
  yields_of_derives_cfgPDA_aux h Yields.nil

/-- **The grammar-simulating pushdown automaton accepts the grammar's language.** For every
context-free grammar $g$ over an alphabet $T$, the language accepted by empty stack by the
one-state pushdown automaton simulating $g$ equals the language generated by $g$. -/
theorem ContextFreeGrammar.cfgPDA_accepts (g : ContextFreeGrammar T) :
    (cfgPDA g).accepts = g.language := by
  ext w
  constructor
  · rintro ⟨q, h⟩
    cases q
    exact mem_language_iff_yields.mpr (yields_of_derives_cfgPDA h)
  · intro hw
    exact ⟨(), derives_cfgPDA_of_yields (mem_language_iff_yields.mp hw)⟩

/-- **Context-free languages are accepted by pushdown automata.** For every context-free language
$L$ over an alphabet $T$ there are a context-free grammar $g$ over $T$ and a pushdown automaton
with input alphabet $T$, a single state, and the terminals and nonterminals of $g$ as stack
alphabet, whose language accepted by empty stack is $L$. -/
theorem IsContextFree.exists_pda_accepts {L : Language T} (hL : L.IsContextFree) :
    ∃ (g : ContextFreeGrammar T) (M : PDA T Unit (Symbol T g.NT)), M.accepts = L := by
  obtain ⟨g, rfl⟩ := hL
  exact ⟨g, cfgPDA g, ContextFreeGrammar.cfgPDA_accepts g⟩

/-- **The grammar-simulating pushdown automaton is finitely supported.** For every context-free
grammar $g$ over an alphabet $T$, the one-state pushdown automaton simulating $g$ is finitely
supported.

The finite sets witnessing this are the set containing the single state, the set of stack
symbols consisting of the initial nonterminal of $g$ and all symbols occurring in right-hand
sides of productions of $g$, and the set of terminals occurring in right-hand sides of
productions of $g$. -/
theorem ContextFreeGrammar.cfgPDA_finitelySupported (g : ContextFreeGrammar T) :
    (cfgPDA g).FinitelySupported := by
  classical
  refine ⟨{()}, insert (Symbol.nonterminal g.initial)
    (g.rules.biUnion fun r => r.output.toFinset),
    g.rules.biUnion fun r =>
      (r.output.filterMap fun s => match s with
        | Symbol.terminal a => some a
        | Symbol.nonterminal _ => none).toFinset,
    Finset.mem_singleton_self (), Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro q _ opt γ _ y hy
    cases q
    refine ⟨Finset.mem_singleton_self (), ?_⟩
    intro γ' hγ'
    obtain ⟨q', pushed⟩ := y
    cases opt with
    | none =>
      obtain ⟨r, hr, rfl, rfl⟩ := mem_cfgStep_none_iff.1 hy
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨r, hr, List.mem_toFinset.mpr hγ'⟩)
    | some a =>
      obtain ⟨rfl, rfl⟩ := mem_cfgStep_some_iff.1 hy
      exact absurd hγ' List.not_mem_nil
  · intro q _ a ha γ hγ
    cases q
    cases γ with
    | nonterminal A => simp [cfgPDA, cfgStep]
    | terminal b =>
      have hb : b ∈ g.rules.biUnion fun r =>
          (r.output.filterMap fun s => match s with
            | Symbol.terminal a => some a
            | Symbol.nonterminal _ => none).toFinset := by
        cases Finset.mem_insert.mp hγ with
        | inl heq => cases heq
        | inr hmem =>
          obtain ⟨r, hr, hrout⟩ := Finset.mem_biUnion.mp hmem
          exact Finset.mem_biUnion.mpr ⟨r, hr,
            List.mem_toFinset.mpr (List.mem_filterMap.mpr
              ⟨Symbol.terminal b, List.mem_toFinset.mp hrout, rfl⟩)⟩
      have hab : a ≠ b := fun h => ha (h ▸ hb)
      simp [cfgPDA, cfgStep, hab]

/-- **Context-free languages are accepted by finitely supported pushdown automata.** For every
context-free language $L$ over an alphabet $T$ there are a context-free grammar $g$ over $T$ and a
finitely supported pushdown automaton with input alphabet $T$, a single state, and the terminals
and nonterminals of $g$ as stack alphabet, whose language accepted by empty stack is $L$. -/
theorem IsContextFree.exists_finitely_supported_pda_accepts {L : Language T}
    (hL : L.IsContextFree) :
    ∃ (g : ContextFreeGrammar T) (M : PDA T Unit (Symbol T g.NT)),
      M.FinitelySupported ∧ M.accepts = L := by
  obtain ⟨g, rfl⟩ := hL
  exact ⟨g, cfgPDA g, ContextFreeGrammar.cfgPDA_finitelySupported g,
    ContextFreeGrammar.cfgPDA_accepts g⟩

end Cslib.Language
