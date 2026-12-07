/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Cslib.Logics.Modal.Unary.Basic

/-!
# Modal logic of stepwise removal

The removal modality chooses a world other than the current one. It checks its first
formula at the chosen world before deletion and its second formula at the original world
after deletion. The semantics restricts a CSLib model to the worlds still present, so both
accessibility and valuation on surviving worlds are inherited from the original model.
The ordinary Atlas modal language embeds into the single-relation case.

See [van Benthem, Mierzewski, and Zaffora Blando, *The Modal Logic of Stepwise Removal*,
Definitions 1.1 and 2.1](https://arxiv.org/abs/2103.05117v1).
-/

@[expose] public section

namespace Cslib.Modal.StepwiseRemoval

universe u v w

/-- An indexed unary CSLib modal model, with one accessibility relation for each index. -/
abbrev Model (World : Type u) (Index : Type v) (Atom : Type w) :=
  Logic.Modal.Model World (PFunctor.linear.{v, 0} Index) Atom

/-- Stepwise-removal formulas, with diamonds indexed by their accessibility relations.
The `remove` constructor extends the ordinary modal grammar by a two-place operator. -/
inductive Formula (Index : Type v) (Atom : Type w) where
  | atom : Atom → Formula Index Atom
  | bot : Formula Index Atom
  | neg : Formula Index Atom → Formula Index Atom
  | or : Formula Index Atom → Formula Index Atom → Formula Index Atom
  | dia : Index → Formula Index Atom → Formula Index Atom
  | remove : Formula Index Atom → Formula Index Atom → Formula Index Atom

namespace Formula

variable {Index : Type v} {Atom : Type w}

/-- Truth is negated falsum. -/
def top : Formula Index Atom := .neg .bot

/-- The usual dual of the indexed diamond. -/
def box (i : Index) (φ : Formula Index Atom) : Formula Index Atom := .neg (.dia i (.neg φ))

/-- The dual of removal: the postcondition must hold after every permitted deletion. -/
def allRemovals (φ ψ : Formula Index Atom) : Formula Index Atom := .neg (.remove φ (.neg ψ))

/-- The difference modality asks whether `φ` holds at another world. -/
def difference (φ : Formula Index Atom) : Formula Index Atom := .remove φ top

/-- Translate ordinary Atlas modal formulas into the single-relation fragment. -/
def ofBasic : Cslib.Modal.Formula Atom → Formula Unit Atom
  | .atom a => .atom a
  | .bot => .bot
  | .imp φ ψ => .or (.neg (ofBasic φ)) (ofBasic ψ)
  | .box φ => (ofBasic φ).box ()

/-- **Embedding of the basic modal language at an index.** Ordinary Atlas modal formulas
translate into stepwise-removal formulas at a chosen relation index `i`: atoms and falsity map
to themselves, an implication `φ → ψ` to `¬φ ∨ ψ`, and `□φ` to the box at index `i`. -/
def ofBasicAt (i : Index) : Cslib.Modal.Formula Atom → Formula Index Atom
  | .atom a => .atom a
  | .bot => .bot
  | .imp φ ψ => .or (.neg (ofBasicAt i φ)) (ofBasicAt i ψ)
  | .box φ => (ofBasicAt i φ).box i

end Formula

variable {World : Type u} {Index : Type v} {Atom : Type w}

/-- Regard a single-relation Atlas Kripke model as an indexed CSLib modal model. -/
def ofKripke (M : KripkeModel World Atom) : Model World Unit Atom :=
  ⟨⟨fun _ s next ↦ M.rel s (next PUnit.unit)⟩, M.valuation⟩

/-- **Relational models with indexed accessibility relations.** A relational model is a
nonempty type of worlds with one accessibility relation per index and a valuation of the
proposition letters. Deleting a world from a relational model restricts its relations and its
valuation to the remaining worlds, which form a relational model again if a world other than the
deleted one remains, rather than keeping the whole model and recording which worlds survive.
Van Benthem, Mierzewski and Zaffora Blando (Definition 1.1) use a relational model `(W, R, V)`
with a single relation `R ⊆ W × W`; here there is one relation for each index. -/
structure RelModel (World : Type u) (Index : Type v) (Atom : Type w) where
  /-- There is at least one world. -/
  nonempty_world : Nonempty World
  /-- The accessibility relations, one per index. -/
  rel : Index → World → World → Prop
  /-- The atoms true at each world. -/
  valuation : World → Atom → Prop

namespace RelModel

/-- **Kripke models as constant-indexed relational models.** An ordinary Kripke model gives a
relational model with its accessibility relation at every index. When the index type is
nonempty, distinct Kripke models give distinct relational models; at an empty index type,
two Kripke models that differ only in their relations give the same one. -/
def ofKripke (M : KripkeModel World Atom) : RelModel World Index Atom :=
  ⟨M.nonempty_world, fun _ ↦ M.rel, M.valuation⟩

/-- **Deletion submodel** `M - {t}`. Removing the world `t` restricts both the accessibility
relations and the valuation to the surviving worlds. A surviving world `s ≠ t` witnesses that
the submodel is nonempty. Van Benthem, Mierzewski and Zaffora Blando (Definition 1.1) remove `t`
from a model `(W, R, V)` with a single relation `R`; here every relation of the family is
restricted. -/
def deletePoint (M : RelModel World Index Atom) (t s : World) (hne : t ≠ s) :
    RelModel { w : World // w ≠ t } Index Atom :=
  ⟨⟨⟨s, fun h ↦ hne h.symm⟩⟩, fun i a b ↦ M.rel i a.val b.val, fun a p ↦ M.valuation a.val p⟩

end RelModel

/-- Satisfaction in the submodel induced by the set of surviving worlds `U`.
The evaluation world is a member of `U`. A deletion cannot remove the evaluation world,
and both witnesses and ordinary modal successors must still be in the current submodel. -/
def SatisfiesIn (M : Model World Index Atom) : Formula Index Atom → (U : Set World) → U → Prop
  | .atom a, _, s => M.v s.val a
  | .bot, _, _ => False
  | .neg φ, U, s => ¬ SatisfiesIn M φ U s
  | .or φ ψ, U, s => SatisfiesIn M φ U s ∨ SatisfiesIn M ψ U s
  | .dia i φ, U, s => ∃ t : U, M.toFrame.diagonal i s.val t.val ∧ SatisfiesIn M φ U t
  | .remove φ ψ, U, s =>
    ∃ (t : U) (hne : t.val ≠ s.val), SatisfiesIn M φ U t ∧
      SatisfiesIn M ψ (U \ {t.val}) ⟨s.val, s.property, fun h ↦ hne h.symm⟩

/-- Satisfaction at a world of the full model. -/
def Satisfies (M : Model World Index Atom) (s : World) (φ : Formula Index Atom) : Prop :=
  SatisfiesIn M φ Set.univ ⟨s, Set.mem_univ s⟩

/-- A formula is satisfiable if it holds at some world in some indexed model.
The universe of permitted carriers is `u`. -/
def Satisfiable (φ : Formula Index Atom) : Prop :=
  ∃ (W : Type u) (M : Model W Index Atom) (s : W), Satisfies M s φ

/-- An indexed box quantifies over exactly the surviving successors. -/
theorem satisfiesIn_box_iff (M : Model World Index Atom) (U : Set World) (s : U)
    (i : Index) (φ : Formula Index Atom) :
    SatisfiesIn M (φ.box i) U s ↔
      ∀ t : U, M.toFrame.diagonal i s.val t.val → SatisfiesIn M φ U t := by
  classical
  constructor
  · intro h t hr
    by_contra hn
    exact h ⟨t, hr, hn⟩
  · rintro h ⟨t, hr, hn⟩
    exact hn (h t hr)

/-- The universal dual quantifies over the same permitted deletions as the diamond. -/
theorem satisfiesIn_allRemovals_iff (M : Model World Index Atom) (U : Set World) (s : U)
    (φ ψ : Formula Index Atom) :
    SatisfiesIn M (φ.allRemovals ψ) U s ↔
      ∀ (t : U) (hne : t.val ≠ s.val), SatisfiesIn M φ U t →
        SatisfiesIn M ψ (U \ {t.val}) ⟨s.val, s.property, fun h ↦ hne h.symm⟩ := by
  classical
  constructor
  · intro h t hne hφ
    by_contra hn
    exact h ⟨t, hne, hφ, hn⟩
  · rintro h ⟨t, hne, hφ, hn⟩
    exact hn (h t hne hφ)

/-- The difference modality is true exactly when its formula holds at a different world. -/
theorem satisfiesIn_difference_iff (M : Model World Index Atom) (U : Set World) (s : U)
    (φ : Formula Index Atom) :
    SatisfiesIn M φ.difference U s ↔ ∃ t : U, t.val ≠ s.val ∧ SatisfiesIn M φ U t := by
  constructor
  · rintro ⟨t, hne, hφ, _⟩
    exact ⟨t, hne, hφ⟩
  · rintro ⟨t, hne, hφ⟩
    exact ⟨t, hne, hφ, not_false⟩

/-- The embedding preserves and reflects satisfaction of ordinary Atlas modal formulas. -/
theorem satisfies_ofBasic (M : KripkeModel World Atom) (s : World) (φ : Cslib.Modal.Formula Atom) :
    Satisfies (ofKripke M) s (Formula.ofBasic φ) ↔ M.Satisfies s φ := by
  induction φ generalizing s with
  | atom | bot => rfl
  | imp φ ψ ihφ ihψ =>
    change (¬ Satisfies (ofKripke M) s (Formula.ofBasic φ) ∨
      Satisfies (ofKripke M) s (Formula.ofBasic ψ)) ↔ (M.Satisfies s φ → M.Satisfies s ψ)
    rw [ihφ, ihψ]
    tauto
  | box φ ih =>
    change SatisfiesIn (ofKripke M) ((Formula.ofBasic φ).box ()) Set.univ ⟨s, Set.mem_univ s⟩ ↔
      ∀ t, M.rel s t → M.Satisfies t φ
    rw [satisfiesIn_box_iff]
    constructor
    · intro h t ht
      exact (ih t).mp (h ⟨t, Set.mem_univ t⟩ ht)
    · intro h t ht
      exact (ih t.val).mpr (h t.val ht)

end Cslib.Modal.StepwiseRemoval
