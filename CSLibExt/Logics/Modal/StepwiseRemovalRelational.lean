/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.StepwiseRemoval
import Mathlib.Tactic.Tauto

/-!
# Relational semantics for stepwise removal

Evaluate formulas using the surviving-set semantics, and identify removal of a point with
passing to the relational model on its complement. This realizes the indexed semantics of
van Benthem, Mierzewski and Zaffora Blando, *The Modal Logic of Stepwise Removal*, Definitions
1.1 and 2.1, <https://arxiv.org/abs/2103.05117v1>.
-/

@[expose] public section

namespace Cslib.Modal.StepwiseRemoval

universe u u' v w

variable {World : Type u} {World' : Type u'} {Index : Type v} {Atom : Type w}

/-- An indexed relational model gives a unary CSLib model on the same worlds, keeping the
valuation and using the relation at `i` for the corresponding indexed modality. -/
def RelModel.toIndexedModel (M : RelModel World Index Atom) : Model World Index Atom :=
  ⟨⟨fun i s next ↦ M.rel i s (next PUnit.unit)⟩, M.valuation⟩

/-- A stepwise-removal formula holds at `s` in a nonempty indexed relational model `M` when
the surviving-set evaluator for its indexed CSLib model holds at `s` with all worlds present. -/
def RelModel.satisfies (M : RelModel World Index Atom) (s : World)
    (φ : Formula Index Atom) : Prop :=
  Satisfies M.toIndexedModel s φ

-- An injective map carrying the current surviving set onto the other one also does so after
-- deleting corresponding worlds. Use the same embedding at every step, including nested cuts.
private theorem satisfiesIn_iff_of_embedding {M : Model World Index Atom}
    {N : Model World' Index Atom} (e : World ↪ World')
    (hv : ∀ s a, M.v s a ↔ N.v (e s) a)
    (hr : ∀ i s t, M.toFrame.diagonal i s t ↔ N.toFrame.diagonal i (e s) (e t))
    (φ : Formula Index Atom) :
    ∀ (U : Set World) (V : Set World') (hmap : ∀ s : U, e s.val ∈ V),
      (∀ t : V, ∃ s : U, e s.val = t.val) → ∀ s : U,
        SatisfiesIn M φ U s ↔ SatisfiesIn N φ V ⟨e s.val, hmap s⟩ := by
  induction φ with
  | atom a =>
    intro U V hmap _ s
    exact hv s.val a
  | bot =>
    intros
    exact Iff.rfl
  | neg φ ih =>
    intro U V hmap honto s
    simp only [SatisfiesIn, ih U V hmap honto s]
  | or φ ψ ihφ ihψ =>
    intro U V hmap honto s
    simp only [SatisfiesIn, ihφ U V hmap honto s, ihψ U V hmap honto s]
  | dia i φ ih =>
    intro U V hmap honto s
    simp only [SatisfiesIn]
    constructor
    · rintro ⟨t, hrel, ht⟩
      exact ⟨⟨e t.val, hmap t⟩, (hr i s.val t.val).mp hrel, (ih U V hmap honto t).mp ht⟩
    · rintro ⟨t, hrel, ht⟩
      obtain ⟨x, hx⟩ := honto t
      have hxt : (⟨e x.val, hmap x⟩ : V) = t := Subtype.ext hx
      subst t
      exact ⟨x, (hr i s.val x.val).mpr hrel, (ih U V hmap honto x).mpr ht⟩
  | remove φ ψ ihφ ihψ =>
    intro U V hmap honto s
    have hmap' (t : U) (x : U \ {t.val}) : e x.val ∈ V \ {e t.val} :=
      ⟨hmap ⟨x.val, x.property.1⟩, fun hx ↦ x.property.2 (e.injective hx)⟩
    have honto' (t : U) (y : V \ {e t.val}) :
        ∃ x : U \ {t.val}, e x.val = y.val := by
      obtain ⟨x, hx⟩ := honto ⟨y.val, y.property.1⟩
      refine ⟨⟨x.val, x.property, ?_⟩, hx⟩
      intro hxt
      exact y.property.2 (hx.symm.trans (congrArg (fun z ↦ e z) hxt))
    simp only [SatisfiesIn]
    constructor
    · rintro ⟨t, hne, ht, hs⟩
      have hne' : e t.val ≠ e s.val := fun h ↦ hne (e.injective h)
      refine ⟨⟨e t.val, hmap t⟩, hne', (ihφ U V hmap honto t).mp ht, ?_⟩
      exact (ihψ _ _ (hmap' t) (honto' t)
        ⟨s.val, s.property, fun h ↦ hne h.symm⟩).mp hs
    · rintro ⟨t, hne, ht, hs⟩
      obtain ⟨x, hx⟩ := honto t
      have hxt : (⟨e x.val, hmap x⟩ : V) = t := Subtype.ext hx
      subst t
      have hne' : x.val ≠ s.val := fun h ↦ hne (congrArg (fun z ↦ e z) h)
      refine ⟨x, hne', (ihφ U V hmap honto x).mpr ht, ?_⟩
      exact (ihψ _ _ (hmap' x) (honto' x)
        ⟨s.val, s.property, fun h ↦ hne' h.symm⟩).mpr hs

private theorem satisfies_deletePoint_iff (M : RelModel World Index Atom) {t s : World}
    (hne : t ≠ s) (φ : Formula Index Atom) :
    (M.deletePoint t s hne).satisfies ⟨s, fun h ↦ hne h.symm⟩ φ ↔
      SatisfiesIn M.toIndexedModel φ (Set.univ \ {t})
        ⟨s, Set.mem_univ s, fun h ↦ hne h.symm⟩ := by
  let e : {x : World // x ≠ t} ↪ World := ⟨Subtype.val, Subtype.val_injective⟩
  let U : Set {x : World // x ≠ t} := Set.univ
  let V : Set World := Set.univ \ {t}
  have hmap (x : U) : e x.val ∈ V := ⟨Set.mem_univ _, x.val.property⟩
  have honto (y : V) : ∃ x : U, e x.val = y.val :=
    ⟨⟨⟨y.val, y.property.2⟩, Set.mem_univ _⟩, rfl⟩
  exact satisfiesIn_iff_of_embedding (M := (M.deletePoint t s hne).toIndexedModel)
    (N := M.toIndexedModel) e (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ Iff.rfl)
    φ U V hmap honto ⟨⟨s, fun h ↦ hne h.symm⟩, Set.mem_univ _⟩

/-- At `s` in an indexed relational model, `⟨-φ⟩ψ` holds exactly when some other world `t`
satisfies `φ` in the original model and `ψ` holds at the surviving `s` in the model with `t`
deleted. The precondition is checked before deletion, the postcondition afterwards. This is
Definition 1.1 of van Benthem, Mierzewski and Zaffora Blando, with indexed relations. -/
theorem RelModel.satisfies_remove (M : RelModel World Index Atom) (s : World)
    (φ ψ : Formula Index Atom) :
    M.satisfies s (.remove φ ψ) ↔ ∃ (t : World) (hne : t ≠ s), M.satisfies t φ ∧
      (M.deletePoint t s hne).satisfies ⟨s, fun h ↦ hne h.symm⟩ ψ := by
  change (∃ (t : (Set.univ : Set World)) (hne : t.val ≠ s), M.satisfies t.val φ ∧
    SatisfiesIn M.toIndexedModel ψ (Set.univ \ {t.val})
      ⟨s, Set.mem_univ s, fun h ↦ hne h.symm⟩) ↔ _
  constructor
  · rintro ⟨t, hne, ht, hs⟩
    exact ⟨t.val, hne, ht, (satisfies_deletePoint_iff M hne ψ).mpr hs⟩
  · rintro ⟨t, hne, ht, hs⟩
    exact ⟨⟨t, Set.mem_univ t⟩, hne, ht, (satisfies_deletePoint_iff M hne ψ).mp hs⟩

/-- Embed a basic modal formula at any chosen relation index `i`. On the indexed relational
model that repeats a Kripke model's relation at every index, the embedding holds at `s` exactly
when the original formula holds there in the Kripke model. -/
theorem RelModel.satisfies_ofBasicAt (i : Index) (M : KripkeModel World Atom) (s : World)
    (φ : Cslib.Modal.Formula Atom) :
    (RelModel.ofKripke (Index := Index) M).satisfies s (Formula.ofBasicAt i φ) ↔
      M.Satisfies s φ := by
  induction φ generalizing s with
  | atom | bot => rfl
  | imp φ ψ ihφ ihψ =>
    change (¬ (RelModel.ofKripke M).satisfies s (Formula.ofBasicAt i φ) ∨
      (RelModel.ofKripke M).satisfies s (Formula.ofBasicAt i ψ)) ↔
      (M.Satisfies s φ → M.Satisfies s ψ)
    rw [ihφ, ihψ]
    tauto
  | box φ ih =>
    change SatisfiesIn (RelModel.ofKripke M).toIndexedModel ((Formula.ofBasicAt i φ).box i)
      Set.univ ⟨s, Set.mem_univ s⟩ ↔ ∀ t, M.rel s t → M.Satisfies t φ
    rw [satisfiesIn_box_iff]
    constructor
    · intro h t ht
      exact (ih t).mp (h ⟨t, Set.mem_univ t⟩ ht)
    · intro h t ht
      exact (ih t.val).mpr (h t.val ht)

end Cslib.Modal.StepwiseRemoval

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

/-- **Semantics of the modal logic of stepwise removal.** For any relation-index type, give
satisfaction at worlds of nonempty indexed relational models. Atoms use the valuation, falsity
holds nowhere, negation and disjunction are classical, and a diamond searches the corresponding
accessibility relation. A removal formula `⟨-φ⟩ψ` holds at `s` exactly when some other world `t`
satisfies `φ` in the original model and `ψ` holds at `s` in the submodel without `t`. A formula
is satisfiable when it holds at a world in some model. For a basic Kripke model `M`,
`RelModel.ofKripke M` keeps its worlds and valuation and repeats `M.rel` at every index.
In that relational model the basic modal embedding at any index preserves and reflects truth
at the same world of `M`.

Source: van Benthem, Mierzewski and Zaffora Blando, *The Modal Logic of Stepwise Removal*,
<https://arxiv.org/abs/2103.05117v1>, Definition 1.1 and the indexed version of Definition 2.1
(the source uses one relation and no primitive falsity). -/
public def mlsrSemantics (Atom : Type w) : MlsrSemantics Atom where
  satisfies M s φ := M.satisfies s φ
  satisfiable {Index} φ := ∃ (World : Type u) (M : RelModel World Index Atom) (s : World),
    M.satisfies s φ
  satisfies_atom _ _ _ := Iff.rfl
  satisfies_bot _ _ := not_false
  satisfies_neg _ _ _ := Iff.rfl
  satisfies_or _ _ _ _ := Iff.rfl
  satisfies_dia M s i φ := by
    change (∃ t : (Set.univ : Set _), M.rel i s t.val ∧ M.satisfies t.val φ) ↔ _
    constructor
    · rintro ⟨t, ht, hφ⟩
      exact ⟨t.val, ht, hφ⟩
    · rintro ⟨t, ht, hφ⟩
      exact ⟨⟨t, Set.mem_univ t⟩, ht, hφ⟩
  satisfies_remove := RelModel.satisfies_remove
  satisfiable_spec _ := Iff.rfl
  basic_agrees := RelModel.satisfies_ofBasicAt

end Cslib.Logic.StepwiseRemovalWanted
