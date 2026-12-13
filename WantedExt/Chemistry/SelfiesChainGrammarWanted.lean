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
# SELFIES queue outputs read by erasure

`erase` reads the SMILES output of a sentential form by deleting its nonterminals.
`outputLanguage ν typeOf name` is the set of all queue outputs: the erasures of the stopped
configurations reachable from the start, including the erasure of a continuation left when
the queue runs out. Mathlib's grammar language, by contrast, requires a fully terminal
derivation.

The chain grammar, its productions and `selfies_chain_grammar_wanted` are in the publicly
imported `Domains.Chemistry.SelfiesChainGrammar`.

Budgets have the meaning used by `MolecularGraph.IsAdmissible`; no assertion about chemical
stability or SMILES syntactic validity is made here.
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
