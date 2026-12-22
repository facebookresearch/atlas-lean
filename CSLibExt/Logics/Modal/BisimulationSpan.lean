/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Bisimulation

/-!
# Bisimulations as spans of bounded morphisms

A nonempty bisimulation gives a model on the related pairs. Its accessibility relation
requires both coordinate steps, and its valuation is pulled back from the first model.
Both projections are bounded morphisms. Conversely, the two images of worlds in a common
source form a bisimulation. Neither projection is required to be onto its whole target.
-/

@[expose] public section

universe u v w z

namespace Cslib.Modal

variable {Atom : Type u} {W : Type v} {V : Type w} {P : Type z}
variable {M : KripkeModel W Atom} {N : KripkeModel V Atom} {R : W → V → Prop}

/-- A model on the nonempty set of related pairs, using accessibility in both coordinates. -/
def bisimulationPairModel (M : KripkeModel W Atom) (N : KripkeModel V Atom)
    (R : W → V → Prop) (inh : Nonempty {p : W × V // R p.1 p.2}) :
    KripkeModel {p : W × V // R p.1 p.2} Atom where
  nonempty_world := inh
  rel p q := M.rel p.val.1 q.val.1 ∧ N.rel p.val.2 q.val.2
  valuation p := M.valuation p.val.1

/-- The first coordinate is a bounded morphism: its back clause uses bisimulation forth. -/
def Bisimulation.pairProjectionLeft (h : Bisimulation M N R)
    (inh : Nonempty {p : W × V // R p.1 p.2}) :
    BoundedMorphism (bisimulationPairModel M N R inh) M where
  toFun p := p.val.1
  atom_iff _ _ := Iff.rfl
  forth := fun e => e.1
  back := by
    intro p x hx
    obtain ⟨y, hy, hxy⟩ := h.forth p.property hx
    exact ⟨⟨(x, y), hxy⟩, ⟨hx, hy⟩, rfl⟩

/-- The second coordinate is a bounded morphism: its back clause uses bisimulation back. -/
def Bisimulation.pairProjectionRight (h : Bisimulation M N R)
    (inh : Nonempty {p : W × V // R p.1 p.2}) :
    BoundedMorphism (bisimulationPairModel M N R inh) N where
  toFun p := p.val.2
  atom_iff p a := h.atom_iff p.property a
  forth := fun e => e.2
  back := by
    intro p y hy
    obtain ⟨x, hx, hxy⟩ := h.back p.property hy
    exact ⟨⟨(x, y), hxy⟩, ⟨hx, hy⟩, rfl⟩

/-- A span relates exactly the pairs that occur as the two images of some world. -/
theorem BoundedMorphism.bisimulation_of_span {Q : KripkeModel P Atom}
    (left : BoundedMorphism Q M) (right : BoundedMorphism Q N) :
    Bisimulation M N (fun x y => ∃ p : P, left p = x ∧ right p = y) where
  atom_iff := by
    rintro _ _ ⟨p, rfl, rfl⟩ a
    exact (left.atom_iff p a).symm.trans (right.atom_iff p a)
  forth := by
    rintro _ _ x' ⟨p, rfl, rfl⟩ hx
    obtain ⟨p', hp', he⟩ := left.back hx
    exact ⟨right p', right.forth hp', p', he, rfl⟩
  back := by
    rintro _ _ y' ⟨p, rfl, rfl⟩ hy
    obtain ⟨p', hp', he⟩ := right.back hy
    exact ⟨left p', left.forth hp', p', rfl, he⟩

/-- Bisimilar pointed worlds are exactly the images of one point under a pair of bounded
morphisms from a common model. The model may be taken in the universe of the product. -/
theorem bisimilar_iff_exists_bounded_span (x : W) (y : V) :
    Bisimulation.Bisimilar M N x y ↔
      ∃ (P' : Type (max v w)) (Q : KripkeModel P' Atom)
        (left : BoundedMorphism Q M) (right : BoundedMorphism Q N) (p : P'),
        left p = x ∧ right p = y := by
  constructor
  · rintro ⟨r, h, hxy⟩
    let p : {p : W × V // r p.1 p.2} := ⟨(x, y), hxy⟩
    let inh : Nonempty {p : W × V // r p.1 p.2} := ⟨p⟩
    exact ⟨_, bisimulationPairModel M N r inh,
      h.pairProjectionLeft inh, h.pairProjectionRight inh, p, rfl, rfl⟩
  · rintro ⟨_, _, left, right, p, hx, hy⟩
    exact ⟨_, left.bisimulation_of_span right, p, hx, hy⟩

end Cslib.Modal
