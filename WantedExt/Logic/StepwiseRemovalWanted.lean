/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Modal logic of stepwise removal

The modal logic of stepwise removal (MLSR) extends the basic modal language with a
binary removal modality `⟨-φ⟩ψ`. This module states its syntax, its relational
semantics with explicit deletion submodels, and satisfiability over Kripke models.

An indexed-model formalization with surviving-set semantics exists in
`CSLibExt/Logics/Modal/StepwiseRemoval.lean` (`Cslib.Modal.StepwiseRemoval`); this
module states the Kripke-grounded version with first-class deletion submodels,
matching the article's dependencies.

Source: J. van Benthem, K. Mierzewski and F. Zaffora Blando, "The modal logic of
stepwise removal", The Review of Symbolic Logic 15(1):36-63, 2022,
doi:10.1017/S1755020320000258; read as arXiv:2103.05117v1,
https://arxiv.org/abs/2103.05117v1, Definitions 1.1 (semantics) and 2.1 (syntax).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.Kripke

@[expose] public section

namespace Cslib.Logic.StepwiseRemovalWanted

universe u v w

/-- **MLSR formulas** (Definition 2.1). Formulas over a type `Atom` of proposition letters
and a type `Index` of accessibility-relation indices: atoms, negation, disjunction, the
indexed possibility modality `◇ᵢ`, and the binary removal modality `⟨-φ⟩ψ`. The
single-relation language is the `Unit` instance. -/
inductive MlsrFormula (Index : Type v) (Atom : Type w) where
  | atom : Atom → MlsrFormula Index Atom
  | neg : MlsrFormula Index Atom → MlsrFormula Index Atom
  | or : MlsrFormula Index Atom → MlsrFormula Index Atom → MlsrFormula Index Atom
  | dia : Index → MlsrFormula Index Atom → MlsrFormula Index Atom
  | remove : MlsrFormula Index Atom → MlsrFormula Index Atom → MlsrFormula Index Atom

namespace MlsrFormula

/-- **Necessity** (dual of possibility): `□ᵢφ` is `¬◇ᵢ¬φ`. -/
def box {Index : Type v} {Atom : Type w} (i : Index) (φ : MlsrFormula Index Atom) :
    MlsrFormula Index Atom :=
  .neg (.dia i (.neg φ))

/-- **Universal removal** (dual of the removal modality): `[-φ]ψ` is `¬⟨-φ⟩¬ψ`; the
postcondition holds after every permitted deletion. -/
def allRemovals {Index : Type v} {Atom : Type w} (φ ψ : MlsrFormula Index Atom) :
    MlsrFormula Index Atom :=
  .neg (.remove φ (.neg ψ))

/-- **Embedding of the basic modal language.** Ordinary modal formulas embed into MLSR
formulas at any index: atoms directly, falsity as `¬(p ∨ ¬p)` for the given atom `p`
(the MLSR grammar has no `⊥`), implication via negation and disjunction, and `□` via
the MLSR box at the given index. -/
def ofBasic {Index : Type v} {Atom : Type w} (p : Atom) (i : Index)
    (φ : Cslib.Modal.Formula Atom) : MlsrFormula Index Atom :=
  match φ with
  | .atom a => .atom a
  | .bot => .neg (.or (.atom p) (.neg (.atom p)))
  | .imp ψ χ => .or (.neg (ofBasic p i ψ)) (ofBasic p i χ)
  | .box ψ => (ofBasic p i ψ).box i

end MlsrFormula

/-- **Relational models with indexed accessibility relations.** A model is a nonempty type
of worlds with one accessibility relation per index and an atom valuation. Ordinary
single-relation Kripke models embed as constant-indexed models (see `MlsrModel.ofKripke`);
the `Unit` instance is the single-relation case. -/
structure MlsrModel (World : Type u) (Index : Type v) (Atom : Type w) where
  /-- There is at least one world. -/
  nonempty_world : Nonempty World
  /-- The accessibility relations, one per index. -/
  rel : Index → World → World → Prop
  /-- The atoms true at each world. -/
  valuation : World → Atom → Prop

namespace MlsrModel

/-- **Kripke models as constant-indexed MLSR models.** Every index carries the Kripke
model's relation. -/
def ofKripke {World : Type u} {Index : Type v} {Atom : Type w}
    (M : Cslib.Modal.KripkeModel World Atom) : MlsrModel World Index Atom :=
  ⟨M.nonempty_world, fun _ => M.rel, M.valuation⟩

/-- **Deletion submodel** `M - {t}`. Removing the world `t` restricts both accessibility and
valuation to the surviving worlds. The surviving world `s ≠ t` witnesses that the residual
is nonempty. -/
def deletePoint {World : Type u} {Index : Type v} {Atom : Type w}
    (M : MlsrModel World Index Atom) (t s : World) (hne : t ≠ s) :
    MlsrModel { w : World // w ≠ t } Index Atom :=
  ⟨⟨⟨s, fun h => hne h.symm⟩⟩, fun i a b => M.rel i a.val b.val,
    fun a p => M.valuation a.val p⟩

end MlsrModel

/-- **MLSR satisfaction and satisfiability** (Definition 1.1). The data of the MLSR
semantics over indexed relational models: a satisfaction relation and a satisfiability
predicate, uniform in the index type, together with the clauses they satisfy — the usual
clauses for atoms, Booleans and possibility, the removal clause evaluating the
postcondition in the deletion submodel, the satisfiability description, and agreement with
Kripke satisfaction on the embedded basic-modal fragment. -/
structure MlsrSemantics (Atom : Type w) where
  /-- Satisfaction of MLSR formulas at worlds of indexed models. -/
  satisfies : { World : Type u } → { Index : Type v } → MlsrModel World Index Atom →
    World → MlsrFormula Index Atom → Prop
  /-- Satisfiability of MLSR formulas. -/
  satisfiable : { Index : Type v } → MlsrFormula Index Atom → Prop
  /-- Atoms hold as the valuation says. -/
  satisfies_atom : ∀ {World : Type u} {Index : Type v}
    (M : MlsrModel World Index Atom) (s : World)
    (a : Atom), satisfies M s (.atom a) ↔ M.valuation s a
  /-- Negation flips satisfaction. -/
  satisfies_neg : ∀ {World : Type u} {Index : Type v}
    (M : MlsrModel World Index Atom) (s : World)
    (φ : MlsrFormula Index Atom), satisfies M s (.neg φ) ↔ ¬ satisfies M s φ
  /-- Disjunction needs one true alternative. -/
  satisfies_or : ∀ {World : Type u} {Index : Type v}
    (M : MlsrModel World Index Atom) (s : World)
    (φ ψ : MlsrFormula Index Atom),
    satisfies M s (.or φ ψ) ↔ (satisfies M s φ ∨ satisfies M s ψ)
  /-- Possibility reaches a successor satisfying the formula. -/
  satisfies_dia : ∀ {World : Type u} {Index : Type v}
    (M : MlsrModel World Index Atom) (s : World)
    (i : Index) (φ : MlsrFormula Index Atom),
    satisfies M s (.dia i φ) ↔ ∃ t, M.rel i s t ∧ satisfies M t φ
  /-- **Removal clause.** `⟨-φ⟩ψ` holds at `s` when some other world `t` satisfies `φ` and
  `ψ` holds at `s` in the deletion submodel `M - {t}`. -/
  satisfies_remove : ∀ {World : Type u} {Index : Type v}
    (M : MlsrModel World Index Atom) (s : World)
    (φ ψ : MlsrFormula Index Atom),
    satisfies M s (.remove φ ψ) ↔
      ∃ (t : World) (hne : t ≠ s), satisfies M t φ ∧
        satisfies (M.deletePoint t s hne) ⟨s, fun h => hne h.symm⟩ ψ
  /-- A formula is satisfiable when true at some point of some model. -/
  satisfiable_spec : ∀ {Index : Type v} (φ : MlsrFormula Index Atom),
    satisfiable φ ↔
      ∃ (World : Type u) (M : MlsrModel World Index Atom) (s : World),
        satisfies M s φ
  /-- MLSR extends basic modal logic: on the embedded fragment, MLSR satisfaction agrees
  with Kripke satisfaction. -/
  basic_agrees : ∀ (p : Atom) {Index : Type v} (i : Index) {World : Type u}
    (M : Cslib.Modal.KripkeModel World Atom) (s : World) (φ : Cslib.Modal.Formula Atom),
    satisfies (MlsrModel.ofKripke M) s (MlsrFormula.ofBasic p i φ) ↔ M.Satisfies s φ

/-- **Semantics of the modal logic of stepwise removal.** The satisfaction relation and
satisfiability predicate for MLSR formulas over indexed relational models, satisfying the
usual clauses for atoms, Booleans and possibility together with the removal clause:
`M, s ⊨ ⟨-φ⟩ψ` iff some `t ≠ s` satisfies `φ` and `ψ` holds at `s` in the submodel
`M - {t}`; a formula is satisfiable iff it holds at some point of some model. Source:
J. van Benthem, K. Mierzewski and F. Zaffora Blando, "The modal logic of stepwise
removal", The Review of Symbolic Logic 15(1):36-63, 2022,
doi:10.1017/S1755020320000258; read as arXiv:2103.05117v1,
https://arxiv.org/abs/2103.05117v1, Definitions 1.1 (semantics) and 2.1 (syntax). -/
public def_wanted mlsrSemantics (Atom : Type w) : MlsrSemantics Atom

end Cslib.Logic.StepwiseRemovalWanted
