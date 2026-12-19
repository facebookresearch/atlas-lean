/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke

/-!
# Rooted path unravelling of a Kripke model

Replace worlds by finite accessibility histories from a chosen root. A successor extends the
history by one edge, and atoms are evaluated at its endpoint. The endpoint map is a bounded
morphism. It preserves and reflects modal truth at each history even when distinct histories
end at the same world. No finiteness assumption on either model is required.
-/

@[expose] public section

namespace Cslib.Modal.KripkeModel

universe u v

variable {W : Type u} {Atom : Type v}

/-- A finite path from `root`, indexed by its last world. Different histories with the
same last world need not be equal. -/
inductive RootPath (M : KripkeModel W Atom) (root : W) : W → Type u where
  /-- The empty path stays at the root. -/
  | nil : RootPath M root root
  /-- Append one edge from the current endpoint. -/
  | snoc {w v : W} : RootPath M root w → M.rel w v → RootPath M root v

/-- The number of edges in a rooted path. -/
def RootPath.length {M : KripkeModel W Atom} {root : W} :
    {w : W} → RootPath M root w → Nat
  | _, .nil => 0
  | _, .snoc path _ => path.length + 1

/-- The model on finite histories, with immediate extensions as the edges and with the
valuation inherited from the endpoint. -/
def unravel (M : KripkeModel W Atom) (root : W) :
    KripkeModel (Σ w : W, RootPath M root w) Atom where
  nonempty_world := ⟨⟨root, .nil⟩⟩
  rel p q := ∃ edge : M.rel p.1 q.1, p.2.snoc edge = q.2
  valuation p a := M.valuation p.1 a

/-- Projection to the last world is a bounded morphism: any edge from the last world can
be appended to the current history. It need not reach worlds outside the rooted component. -/
def unravelEndpoint (M : KripkeModel W Atom) (root : W) : BoundedMorphism (M.unravel root) M where
  toFun := Sigma.fst
  atom_iff _ _ := Iff.rfl
  forth := by
    rintro _ _ ⟨edge, _⟩
    exact edge
  back := by
    intro p w edge
    exact ⟨⟨w, p.2.snoc edge⟩, ⟨edge, rfl⟩, rfl⟩

/-- Every edge in the unravelled model increases the path length by exactly one. -/
theorem unravel_rel_length {M : KripkeModel W Atom} {root : W}
    {p q : Σ w : W, RootPath M root w} (h : (M.unravel root).rel p q) :
    q.2.length = p.2.length + 1 := by
  obtain ⟨_, hpath⟩ := h
  rw [← hpath]
  rfl

/-- Satisfaction at a path agrees with satisfaction at its endpoint. -/
theorem unravel_satisfies_iff (M : KripkeModel W Atom) (root : W)
    (p : Σ w : W, RootPath M root w) (φ : Formula Atom) :
    (M.unravel root).Satisfies p φ ↔ M.Satisfies p.1 φ :=
  (M.unravelEndpoint root).satisfies_iff φ p

end Cslib.Modal.KripkeModel
