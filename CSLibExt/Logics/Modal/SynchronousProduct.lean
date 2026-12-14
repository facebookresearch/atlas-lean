/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke

/-!
# Synchronous products of Kripke models

A synchronous edge advances both coordinates. With the valuation pulled back from the left
model, the first projection preserves modal truth when every world of the right model has a
successor. Without that condition, a dead end on the right can block a left-hand move.
-/

@[expose] public section

namespace Cslib.Modal.KripkeModel

universe u v a b

variable {W : Type u} {V : Type v} {Atom : Type a} {OtherAtom : Type b}

/-- Both coordinates must take an accessibility edge. Atoms are evaluated in the left model;
only the frame of the right model is used. -/
def synchronousProduct (M : KripkeModel W Atom) (N : KripkeModel V OtherAtom) :
    KripkeModel (W × V) Atom where
  nonempty_world := by
    obtain ⟨w⟩ := M.nonempty_world
    obtain ⟨v⟩ := N.nonempty_world
    exact ⟨(w, v)⟩
  rel p q := M.rel p.1 q.1 ∧ N.rel p.2 q.2
  valuation p atom := M.valuation p.1 atom

/-- A pair has a synchronous successor exactly when each of its coordinates has a successor. -/
theorem synchronousProduct_hasSuccessor_iff (M : KripkeModel W Atom)
    (N : KripkeModel V OtherAtom) (w : W) (v : V) :
    (∃ q, (M.synchronousProduct N).rel (w, v) q) ↔
      (∃ w', M.rel w w') ∧ (∃ v', N.rel v v') := by
  constructor
  · rintro ⟨⟨w', v'⟩, hw, hv⟩
    exact ⟨⟨w', hw⟩, ⟨v', hv⟩⟩
  · rintro ⟨⟨w', hw⟩, ⟨v', hv⟩⟩
    exact ⟨(w', v'), hw, hv⟩

/-- If the right frame is serial, each left successor lifts to a synchronous successor. -/
def synchronousProductFst (M : KripkeModel W Atom) (N : KripkeModel V OtherAtom)
    (hSerial : ∀ v, ∃ v', N.rel v v') : BoundedMorphism (M.synchronousProduct N) M where
  toFun := Prod.fst
  atom_iff _ _ := Iff.rfl
  forth := fun h => h.1
  back := by
    intro p w' hw
    obtain ⟨v', hv⟩ := hSerial p.2
    exact ⟨(w', v'), ⟨hw, hv⟩, rfl⟩

/-- With a serial right frame, truth at a pair agrees with truth at its left coordinate. -/
theorem synchronousProduct_satisfies_iff (M : KripkeModel W Atom)
    (N : KripkeModel V OtherAtom) (hSerial : ∀ v, ∃ v', N.rel v v')
    (p : W × V) (φ : Formula Atom) :
    (M.synchronousProduct N).Satisfies p φ ↔ M.Satisfies p.1 φ :=
  (M.synchronousProductFst N hSerial).satisfies_iff φ p

/-- With a serial right frame, global truth for the pulled-back valuation agrees with global
truth in the left model. The first projection is surjective by nonemptiness on the right. -/
theorem synchronousProduct_valid_iff (M : KripkeModel W Atom)
    (N : KripkeModel V OtherAtom) (hSerial : ∀ v, ∃ v', N.rel v v') (φ : Formula Atom) :
    (M.synchronousProduct N).Valid φ ↔ M.Valid φ := by
  apply (M.synchronousProductFst N hSerial).valid_iff_of_surjective _ φ
  intro w
  obtain ⟨v⟩ := N.nonempty_world
  exact ⟨(w, v), rfl⟩

end Cslib.Modal.KripkeModel
