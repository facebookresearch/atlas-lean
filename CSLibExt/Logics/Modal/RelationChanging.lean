/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
meta import Mathlib.Init

/-!
# Relation-changing modal logics

A dynamic diamond edits one edge of a Kripke model before evaluating its body. Local diamonds
edit an edge out of the current world and move to its other endpoint. Global diamonds edit an
edge anywhere and stay at the current world. A swap deletes the chosen directed edge and then
adds the reverse edge. The valuation and the type of worlds are unchanged.

This module uses arbitrary atom types; `ℕ` gives the countably infinite supply of atoms in the
reference. It defines the six dynamic diamonds, their fragments and satisfiability, and connects
the ordinary modal fragment to `KripkeModel.Satisfies`.

## References

* Carlos Areces, Raúl Fervari, Guillaume Hoffmann and Mauricio Martel,
  *Relation-changing logics as fragments of hybrid logics*, GandALF 2016,
  [arXiv:1609.04086v1](https://arxiv.org/abs/1609.04086v1), §2, Definitions 1–3.
-/

@[expose] public section

namespace Cslib.Modal.RelationChanging

universe u v

/-- The three ways in which a dynamic diamond can update an accessibility relation. -/
inductive Edit where
  | delete
  | add
  | reverse
  deriving DecidableEq, Repr

namespace Edit

variable {World : Type v} {Atom : Type u}

/-- A bridge selects a non-edge; sabotage and swap select an existing edge. -/
def Enabled (edit : Edit) (M : KripkeModel World Atom) (a b : World) : Prop :=
  match edit with
  | .delete | .reverse => M.rel a b
  | .add => ¬ M.rel a b

/-- Update the accessibility relation `R` while keeping the worlds and valuation unchanged.
Deletion removes `(a, b)`, insertion adds `(a, b)`, and reversal removes `(a, b)` before
adding `(b, a)`. In particular, reversing a self-loop preserves it. -/
def update (edit : Edit) (M : KripkeModel World Atom) (a b : World) :
    KripkeModel World Atom :=
  { M with rel := fun x y =>
      match edit with
      | .delete => M.rel x y ∧ ¬ (x = a ∧ y = b)
      | .add => M.rel x y ∨ (x = a ∧ y = b)
      | .reverse => (M.rel x y ∧ ¬ (x = a ∧ y = b)) ∨ (x = b ∧ y = a) }

/-- Edge updates do not change the truth of atoms. -/
@[simp] theorem update_valuation (edit : Edit) (M : KripkeModel World Atom)
    (a b x : World) (p : Atom) : (edit.update M a b).valuation x p ↔ M.valuation x p :=
  Iff.rfl

/-- Removing an edge excludes precisely the indicated ordered pair. -/
@[simp] theorem delete_rel (M : KripkeModel World Atom) (a b x y : World) :
    (delete.update M a b).rel x y ↔ M.rel x y ∧ ¬ (x = a ∧ y = b) :=
  Iff.rfl

/-- The relation after insertion is the old relation together with exactly the pair `(a, b)`. -/
@[simp] theorem add_rel (M : KripkeModel World Atom) (a b x y : World) :
    (add.update M a b).rel x y ↔ M.rel x y ∨ (x = a ∧ y = b) :=
  Iff.rfl

/-- Reversing an edge is deletion followed by insertion of the opposite ordered pair. -/
@[simp] theorem reverse_rel (M : KripkeModel World Atom) (a b x y : World) :
    (reverse.update M a b).rel x y ↔
      (M.rel x y ∧ ¬ (x = a ∧ y = b)) ∨ (x = b ∧ y = a) :=
  Iff.rfl

end Edit

/-- A local modality edits an outgoing edge and moves; a global one edits anywhere and stays. -/
inductive Scope where
  | localStep
  | globalStep
  deriving DecidableEq, Repr

/-- Formulas of relation-changing modal logic. A pair of a `Scope` and an `Edit` chooses
one of the six dynamic diamonds. -/
inductive Formula (Atom : Type u) where
  | bot
  | atom (p : Atom)
  | neg (φ : Formula Atom)
  | and (φ ψ : Formula Atom)
  | dia (φ : Formula Atom)
  | dynamic (scope : Scope) (edit : Edit) (φ : Formula Atom)
  deriving DecidableEq, Repr

namespace Formula

variable {Atom : Type u} {World : Type v}

/-- Only the specified dynamic diamonds occur. The other connectives are always allowed. -/
def UsesOnly (allowed : Scope → Edit → Prop) : Formula Atom → Prop
  | .bot | .atom _ => True
  | .neg φ | .dia φ => φ.UsesOnly allowed
  | .and φ ψ => φ.UsesOnly allowed ∧ ψ.UsesOnly allowed
  | .dynamic scope edit φ => allowed scope edit ∧ φ.UsesOnly allowed

/-- Satisfaction at a world of a Kripke model. The edit's precondition is checked in the
current model, but the subformula is evaluated in the updated model. -/
def Satisfies : Formula Atom → KripkeModel World Atom → World → Prop
  | .bot, _, _ => False
  | .atom p, M, w => M.valuation w p
  | .neg φ, M, w => ¬ φ.Satisfies M w
  | .and φ ψ, M, w => φ.Satisfies M w ∧ ψ.Satisfies M w
  | .dia φ, M, w => ∃ v, M.rel w v ∧ φ.Satisfies M v
  | .dynamic .localStep edit φ, M, w =>
    ∃ v, edit.Enabled M w v ∧ φ.Satisfies (edit.update M w v) v
  | .dynamic .globalStep edit φ, M, w =>
    ∃ a b, edit.Enabled M a b ∧ φ.Satisfies (edit.update M a b) w

/-- A formula is satisfiable if it holds at a world of some Kripke model. The universe `v`
is the universe of the carrier of the witnessing model. -/
def Satisfiable (φ : Formula Atom) : Prop :=
  ∃ (World : Type v) (M : KripkeModel World Atom) (w : World), φ.Satisfies M w

/-- Translate the existing basic modal syntax, expressing implication by negation and
conjunction and expressing necessity by the dual of possibility. -/
def ofBasic : Cslib.Modal.Formula Atom → Formula Atom
  | .bot => .bot
  | .atom p => .atom p
  | .imp φ ψ => .neg (.and (ofBasic φ) (.neg (ofBasic ψ)))
  | .box φ => .neg (.dia (.neg (ofBasic φ)))

/-- Translating an ordinary modal formula introduces no dynamic diamond. -/
@[simp] theorem usesOnly_ofBasic (allowed : Scope → Edit → Prop) (φ : Cslib.Modal.Formula Atom) :
    (ofBasic φ).UsesOnly allowed := by
  induction φ <;> simp_all only [ofBasic, UsesOnly, and_true]

/-- On the embedded basic modal language, satisfaction is the existing Kripke semantics. -/
@[simp] theorem satisfies_ofBasic (φ : Cslib.Modal.Formula Atom)
    (M : KripkeModel World Atom) (w : World) :
    (ofBasic φ).Satisfies M w ↔ M.Satisfies w φ := by
  induction φ generalizing w with
  | bot => rfl
  | atom p => rfl
  | imp φ ψ hφ hψ =>
    simp only [ofBasic, Satisfies, KripkeModel.Satisfies, hφ, hψ]
    exact ⟨fun h hp => Classical.byContradiction (fun hn => h ⟨hp, hn⟩),
      fun h k => k.2 (h k.1)⟩
  | box φ hφ =>
    simp only [ofBasic, Satisfies, KripkeModel.Satisfies, hφ]
    constructor
    · exact fun h v hv => Classical.byContradiction (fun hn => h ⟨v, hv, hn⟩)
    · intro h k
      obtain ⟨v, hv, hn⟩ := k
      exact hn (h v hv)

end Formula
end Cslib.Modal.RelationChanging
