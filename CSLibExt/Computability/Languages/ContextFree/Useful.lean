/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Yields

/-!
# Useful nonterminals

A nonterminal of a context-free grammar is *useful* when it appears in some derivation of some
sentence: some sentential form derived from the initial nonterminal contains it and derives a word
of terminals. A useful nonterminal is productive, deriving some word of terminals
(`Cslib.Language.IsUseful.exists_derives`), and reachable from the initial nonterminal. A grammar
all of whose nonterminals are useful is also called *reduced*; this is not the sense of
`Cslib.Language.IsReduced`, which forbids empty and unit productions.

## Main definitions

* `Cslib.Language.IsUseful`: a useful nonterminal.

## Main results

* `Cslib.Language.IsUseful.exists_derives`: a useful nonterminal derives some word of terminals.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Language

variable {T : Type*} {g : ContextFreeGrammar T}

/-- **Useful nonterminal.** A nonterminal $A$ of a context-free grammar $g$ with initial
nonterminal $S$ is useful when it appears in some derivation of some sentence: there are
sentential forms $u$ and $v$ and a word of terminals $x$ such that $S \Rightarrow^* u A v$ and
$u A v \Rightarrow^* x$ in $g$, where $\Rightarrow^*$ is derivation in zero or more rewriting
steps (`ContextFreeGrammar.Derives`) and $x$ is read as a string of terminal symbols.

Source: D. Grune and C. J. H. Jacobs, *Parsing Techniques: A Practical Guide*, Ellis Horwood,
Chichester, 1990, Section 2.8, pp. 56–57 (useless non-terminals: the rules that are not useless
are those that can be involved in the production of a sentence), and Sections 4.2.3.3 and 4.2.3.4,
pp. 96–97 (non-productive and non-reachable non-terminals, which "proper" grammars do not have);
the authors' posting at <https://dickgrune.com/Books/PTAPG_1st_Edition/BookBody.pdf>. -/
def IsUseful (g : ContextFreeGrammar T) (A : g.NT) : Prop :=
  ∃ (u v : List (Symbol T g.NT)) (x : List T),
    g.Derives [Symbol.nonterminal g.initial] (u ++ Symbol.nonterminal A :: v) ∧
      g.Derives (u ++ Symbol.nonterminal A :: v) (x.map Symbol.terminal)

/-- **A useful nonterminal derives a word of terminals.** Let $g$ be a context-free grammar. If a
nonterminal $A$ of $g$ is useful, then $A \Rightarrow^* y$ in $g$ for some word of terminals $y$,
read as a string of terminal symbols.

Source: derived here; D. Grune and C. J. H. Jacobs, *Parsing Techniques: A Practical Guide*,
Ellis Horwood, Chichester, 1990, Section 2.8.3, p. 57, define non-productive non-terminals. -/
theorem IsUseful.exists_derives {A : g.NT} (h : IsUseful g A) :
    ∃ y : List T, g.Derives [Symbol.nonterminal A] (y.map Symbol.terminal) := by
  obtain ⟨u, v, x, -, hx⟩ := h
  obtain ⟨x₁, x₂, -, -, h₂⟩ := (yields_of_derives hx).append_inv
  obtain ⟨y, z, -, hy, -⟩ :=
    (show Yields g ([Symbol.nonterminal A] ++ v) x₂ from h₂).append_inv
  exact ⟨y, derives_of_yields hy⟩

end Cslib.Language
