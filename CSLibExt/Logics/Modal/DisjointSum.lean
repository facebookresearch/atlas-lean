/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke

/-!
# Disjoint sums of Kripke models

A disjoint sum retains the accessibility relation and valuation in each component and adds no
edges between components. The inclusions are bounded morphisms, so modal truth at a world
is unchanged. A formula is true at every world of the sum exactly when it is true at every
world of both component models, with their given valuations.
-/

@[expose] public section

namespace Cslib.Modal.KripkeModel

universe u v a

variable {W : Type u} {V : Type v} {Atom : Type a}

/-- Combine two models on disjoint world types, with no cross-component edges. -/
def disjointSum (M : KripkeModel W Atom) (N : KripkeModel V Atom) :
    KripkeModel (W ⊕ V) Atom where
  nonempty_world := by
    obtain ⟨w⟩ := M.nonempty_world
    exact ⟨.inl w⟩
  rel
    | .inl w, .inl w' => M.rel w w'
    | .inr v, .inr v' => N.rel v v'
    | _, _ => False
  valuation := Sum.elim M.valuation N.valuation

/-- Inclusion of the left component is a bounded morphism. -/
def disjointSumInl (M : KripkeModel W Atom) (N : KripkeModel V Atom) :
    BoundedMorphism M (M.disjointSum N) where
  toFun := Sum.inl
  atom_iff _ _ := Iff.rfl
  forth := fun h => h
  back := by
    intro w v h
    cases v with
    | inl w' => exact ⟨w', h, rfl⟩
    | inr _ => exact False.elim h

/-- Inclusion of the right component is a bounded morphism. -/
def disjointSumInr (M : KripkeModel W Atom) (N : KripkeModel V Atom) :
    BoundedMorphism N (M.disjointSum N) where
  toFun := Sum.inr
  atom_iff _ _ := Iff.rfl
  forth := fun h => h
  back := by
    intro v w h
    cases w with
    | inl _ => exact False.elim h
    | inr v' => exact ⟨v', h, rfl⟩

/-- Satisfaction at a left world agrees with satisfaction in the left component. -/
@[simp] theorem disjointSum_satisfies_inl (M : KripkeModel W Atom) (N : KripkeModel V Atom)
    (w : W) (φ : Formula Atom) : (M.disjointSum N).Satisfies (.inl w) φ ↔ M.Satisfies w φ :=
  ((M.disjointSumInl N).satisfies_iff φ w).symm

/-- Satisfaction at a right world agrees with satisfaction in the right component. -/
@[simp] theorem disjointSum_satisfies_inr (M : KripkeModel W Atom) (N : KripkeModel V Atom)
    (v : V) (φ : Formula Atom) : (M.disjointSum N).Satisfies (.inr v) φ ↔ N.Satisfies v φ :=
  ((M.disjointSumInr N).satisfies_iff φ v).symm

/-- Global validity for the given valuations in the disjoint sum is equivalent to global
validity in both component models. -/
theorem disjointSum_valid_iff (M : KripkeModel W Atom) (N : KripkeModel V Atom)
    (φ : Formula Atom) : (M.disjointSum N).Valid φ ↔ M.Valid φ ∧ N.Valid φ := by
  constructor
  · intro h
    exact ⟨fun w => (M.disjointSum_satisfies_inl N w φ).mp (h (.inl w)),
      fun v => (M.disjointSum_satisfies_inr N v φ).mp (h (.inr v))⟩
  · rintro ⟨hM, hN⟩ (w | v)
    · exact (M.disjointSum_satisfies_inl N w φ).mpr (hM w)
    · exact (M.disjointSum_satisfies_inr N v φ).mpr (hN v)

end Cslib.Modal.KripkeModel
