/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Modal logic of stepwise removal

The modal logic of stepwise removal (MLSR) extends the basic modal language with a
binary removal modality `⟨-φ⟩ψ`. This module states its relational semantics with explicit
deletion submodels and satisfiability over relational models.

The syntax, its duals and the relational models with first-class deletion submodels are those
of `CSLibExt/Logics/Modal/StepwiseRemoval.lean` (`Cslib.Modal.StepwiseRemoval`): the formulas
are the indexed version of the source's Definition 2.1, with primitive falsity, and the removal
clause is that of Definition 1.1. That module also gives a surviving-set semantics; this module
states the semantics that evaluates the postcondition in the deletion submodel itself.

Source: J. van Benthem, K. Mierzewski and F. Zaffora Blando, "The modal logic of
stepwise removal", The Review of Symbolic Logic 15(1):36-63, 2022,
doi:10.1017/S1755020320000258; read as arXiv:2103.05117v1,
https://arxiv.org/abs/2103.05117v1, Definitions 1.1 (removal clause) and 2.1 (syntax).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.StepwiseRemoval

@[expose] public section

namespace Cslib.Logic.StepwiseRemovalWanted

open Cslib.Modal.StepwiseRemoval

universe u v w

/-- **MLSR satisfaction and satisfiability.** The data of the semantics of the modal logic of
stepwise removal (van Benthem, Mierzewski and Zaffora Blando, "The modal logic of stepwise
removal") over relational models with indexed accessibility relations: a satisfaction relation
and a satisfiability predicate on the indexed formulas (the indexed version of the paper's
Definition 2.1), uniform in the index type, together with the clauses they satisfy: the usual
clauses for atoms, falsity, Booleans and possibility, the removal clause of the paper's
Definition 1.1 evaluating the postcondition in the deletion submodel, the satisfiability
description, and agreement with Kripke satisfaction on the embedded basic-modal fragment. The
paper's own language (Definition 2.1) has a single diamond and no primitive falsity,
`φ ::= p | ¬φ | (φ ∨ φ) | ◇φ | ⟨-φ⟩φ`, and its removal clause (Definition 1.1) is stated for a
model `(W, R, V)` with a single relation `R`. -/
structure MlsrSemantics (Atom : Type w) where
  /-- Satisfaction of MLSR formulas at worlds of relational models. -/
  satisfies : { World : Type u } → { Index : Type v } → RelModel World Index Atom →
    World → Formula Index Atom → Prop
  /-- Satisfiability of MLSR formulas. -/
  satisfiable : { Index : Type v } → Formula Index Atom → Prop
  /-- Atoms hold as the valuation says. -/
  satisfies_atom : ∀ {World : Type u} {Index : Type v}
    (M : RelModel World Index Atom) (s : World)
    (a : Atom), satisfies M s (.atom a) ↔ M.valuation s a
  /-- Falsity holds nowhere. -/
  satisfies_bot : ∀ {World : Type u} {Index : Type v}
    (M : RelModel World Index Atom) (s : World), ¬ satisfies M s .bot
  /-- Negation flips satisfaction. -/
  satisfies_neg : ∀ {World : Type u} {Index : Type v}
    (M : RelModel World Index Atom) (s : World)
    (φ : Formula Index Atom), satisfies M s (.neg φ) ↔ ¬ satisfies M s φ
  /-- Disjunction needs one true alternative. -/
  satisfies_or : ∀ {World : Type u} {Index : Type v}
    (M : RelModel World Index Atom) (s : World)
    (φ ψ : Formula Index Atom),
    satisfies M s (.or φ ψ) ↔ (satisfies M s φ ∨ satisfies M s ψ)
  /-- Possibility reaches a successor satisfying the formula. -/
  satisfies_dia : ∀ {World : Type u} {Index : Type v}
    (M : RelModel World Index Atom) (s : World)
    (i : Index) (φ : Formula Index Atom),
    satisfies M s (.dia i φ) ↔ ∃ t, M.rel i s t ∧ satisfies M t φ
  /-- **Removal clause.** `⟨-φ⟩ψ` holds at `s` when some other world `t` satisfies `φ` and
  `ψ` holds at `s` in the deletion submodel `M - {t}`. -/
  satisfies_remove : ∀ {World : Type u} {Index : Type v}
    (M : RelModel World Index Atom) (s : World)
    (φ ψ : Formula Index Atom),
    satisfies M s (.remove φ ψ) ↔
      ∃ (t : World) (hne : t ≠ s), satisfies M t φ ∧
        satisfies (M.deletePoint t s hne) ⟨s, fun h ↦ hne h.symm⟩ ψ
  /-- A formula is satisfiable when true at some point of some model. -/
  satisfiable_spec : ∀ {Index : Type v} (φ : Formula Index Atom),
    satisfiable φ ↔
      ∃ (World : Type u) (M : RelModel World Index Atom) (s : World),
        satisfies M s φ
  /-- MLSR extends basic modal logic: on the embedded fragment, MLSR satisfaction agrees
  with Kripke satisfaction. -/
  basic_agrees : ∀ {Index : Type v} (i : Index) {World : Type u}
    (M : Cslib.Modal.KripkeModel World Atom) (s : World) (φ : Cslib.Modal.Formula Atom),
    satisfies (RelModel.ofKripke M) s (Formula.ofBasicAt i φ) ↔ M.Satisfies s φ

/-- **Semantics of the modal logic of stepwise removal.** The satisfaction relation and
satisfiability predicate for MLSR formulas over relational models with indexed accessibility
relations, satisfying the usual clauses for atoms, falsity, Booleans and possibility together
with the removal clause: `M, s ⊨ ⟨-φ⟩ψ` iff some `t ≠ s` satisfies `φ` and `ψ` holds at `s`
in the submodel `M - {t}`; a formula is satisfiable iff it holds at some point of some model.
Source: J. van Benthem, K. Mierzewski and F. Zaffora Blando, "The modal logic of stepwise
removal", The Review of Symbolic Logic 15(1):36-63, 2022, doi:10.1017/S1755020320000258; read
as arXiv:2103.05117v1, https://arxiv.org/abs/2103.05117v1, Definition 1.1 (removal clause) and
the indexed version of Definition 2.1 (syntax). -/
public def_wanted mlsrSemantics (Atom : Type w) : MlsrSemantics Atom

end Cslib.Logic.StepwiseRemovalWanted
