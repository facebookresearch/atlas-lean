/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Cheminformatics.ValenceMolecularGraph
public import Mathlib.Computability.ContextFreeGrammar
public import Domains.Chemistry.SelfiesChainGrammar

/-!
# The SELFIES chain-derivation grammar

Atom symbols select productions; they are not the terminal words parsed by the grammar.
The finite type `P` indexes the chosen atom spellings, `typeOf : P → A` names their atom
types, and `name : P → String` gives their atom parts. This explicitly fixes a finite
atom-symbol alphabet, independently of the finite atom-type universe: finiteness of `A`
alone would not make an unrestricted collection of spellings finite.

Terminals are SMILES characters. `none` is the start nonterminal; `some j` is `X_(j+1)`.
There is no `X_0` nonterminal. Queue exhaustion reads a sentential form by erasure, whereas
Mathlib's grammar language requires a fully terminal derivation.

This is the chain layer of the later library grammar. Branch and ring symbols, argument
consumption, recursion, restoration of a parent site, and deferred ring-budget updates
are outside its alphabet and transition relation. Budgets have the meaning used by
`MolecularGraph.IsAdmissible`; no assertion about chemical stability or SMILES syntactic
validity is made here.

The definitions `BondPart`, `BondPart.order`, `BondPart.spelling`, `BondPart.demote`,
`organicSubset`, `renderAtom`, `maxBudget`, `Nonterminal`, `continuation`, `selectedRule`,
`chainGrammar`, `nonterminals`, `QueueStep` and `Stopped` are now defined in
`Domains.Chemistry.SelfiesChainGrammar`, and the theorem `selfies_chain_grammar_wanted` is
proved there. This module keeps `erase` and `outputLanguage`.
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.SelfiesChainGrammarWanted

open ValenceMolecularGraph

/-- Delete nonterminals to read the SMILES output of a sentential form. -/
def erase {N : Type} (w : List (Symbol Char N)) : List Char :=
  w.filterMap (fun x => match x with
    | .terminal c => some c
    | .nonterminal _ => none)

/-- All queue outputs, including erasure of a continuation left by queue exhaustion. -/
def outputLanguage {A P : Type} [Fintype A] (ν : A → ℕ) (typeOf : P → A)
    (name : P → String) : Language Char :=
  {w | ∃ q c,
    Relation.ReflTransGen (QueueStep ν typeOf name)
      (q, [.nonterminal none]) c ∧ Stopped c ∧ erase c.2 = w}

end Domains.Chemistry.Cheminformatics.SelfiesChainGrammarWanted
