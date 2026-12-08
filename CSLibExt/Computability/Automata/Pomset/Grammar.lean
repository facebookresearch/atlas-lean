/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Pomset.Order

/-!
# Context-free pomset grammars

Productions replace a nonterminal by a term, not by a word: a right-hand side can place its
subderivations in parallel. The inductive semantics below is by finite derivation trees.
Kappé et al., *On series-parallel pomset languages*, §6, <https://arxiv.org/abs/1812.03058v2>.
-/

@[expose] public section

namespace Cslib.Pomset

/-- Pomset grammar terms, with ε, letters, nonterminals, and both products. -/
inductive Term (N α : Type*) where
  | empty | letter (a : α) | var (n : N)
  | seq (t u : Term N α) | par (t u : Term N α)

/-- A finite context-free pomset grammar with a designated start symbol. -/
structure Grammar (N α : Type*) [Finite N] where
  start : N
  rules : Finset (N × Term N α)

/-- A finite grammar derivation for a term. At a variable, choose a production and derive
its right-hand side. At a product, derive its two factors and compose their pomsets. -/
inductive Grammar.Derives {N α : Type*} [Finite N] (G : Grammar N α) :
    Term N α → Pom α → Prop where
  | empty : G.Derives .empty empty
  | letter (a : α) : G.Derives (.letter a) (atom a)
  | rule {n t u} : (n, t) ∈ G.rules → G.Derives t u → G.Derives (.var n) u
  | seq {t v u w} : G.Derives t u → G.Derives v w → G.Derives (.seq t v) (seq u w)
  | par {t v u w} : G.Derives t u → G.Derives v w → G.Derives (.par t v) (par u w)

/-- The pomsets derivable from the distinguished start nonterminal. -/
def Grammar.language {N α : Type*} [Finite N] (G : Grammar N α) : Set (Pom α) :=
  {u | G.Derives (.var G.start) u}

/-- A context-free grammar can derive only series-parallel pomsets. -/
theorem Grammar.Derives.seriesParallel {N α : Type*} [Finite N] {G : Grammar N α}
    {t : Term N α} {u : Pom α} (h : G.Derives t u) : SeriesParallel u := by
  induction h with
  | empty => exact .empty
  | letter a => exact .atom a
  | rule _ _ ih => exact ih
  | seq _ _ ih jh => exact .seq ih jh
  | par _ _ ih jh => exact .par ih jh

end Cslib.Pomset
