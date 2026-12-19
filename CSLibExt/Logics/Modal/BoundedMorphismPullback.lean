/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke

/-!
# Fibered Kripke models over a common target

Pair worlds whose images under two bounded morphisms agree. When such pairs exist, they form
a Kripke model with synchronized edges and bounded coordinate projections. A commuting pair
of maps into the two sources need not give a bounded morphism into this model: lifting an
edge requires a single successor that realizes both coordinates at once.
-/

@[expose] public section

namespace Cslib.Modal.BoundedMorphism

universe u v w x y

variable {Atom : Type u} {W : Type v} {V : Type w} {U : Type x} {Z : Type y}
variable {M : KripkeModel W Atom} {N : KripkeModel V Atom} {P : KripkeModel U Atom}
variable {D : KripkeModel Z Atom}

/-- Pairs of worlds with equal images in the common target. -/
abbrev FiberWorlds (f : BoundedMorphism M P) (g : BoundedMorphism N P) :=
  {p : W × V // f p.1 = g p.2}

/-- The model of equal-image pairs. Both coordinates take a step, and the valuation is
inherited from the left coordinate. A shared image is needed for nonemptiness. -/
def fiberedModel (f : BoundedMorphism M P) (g : BoundedMorphism N P)
    (hworlds : Nonempty (FiberWorlds f g)) : KripkeModel (FiberWorlds f g) Atom where
  nonempty_world := hworlds
  rel p q := M.rel p.val.1 q.val.1 ∧ N.rel p.val.2 q.val.2
  valuation p a := M.valuation p.val.1 a

/-- A left successor lifts by matching its image with a right successor. -/
def fiberedFst (f : BoundedMorphism M P) (g : BoundedMorphism N P)
    (hworlds : Nonempty (FiberWorlds f g)) : BoundedMorphism (fiberedModel f g hworlds) M where
  toFun p := p.val.1
  atom_iff _ _ := Iff.rfl
  forth h := h.1
  back := by
    intro p w hw
    have he : P.rel (g p.val.2) (f w) := p.property ▸ f.forth hw
    obtain ⟨v, hv, heq⟩ := g.back he
    exact ⟨⟨(w, v), heq.symm⟩, ⟨hw, hv⟩, rfl⟩

/-- A right successor lifts by matching its image with a left successor. -/
def fiberedSnd (f : BoundedMorphism M P) (g : BoundedMorphism N P)
    (hworlds : Nonempty (FiberWorlds f g)) : BoundedMorphism (fiberedModel f g hworlds) N where
  toFun p := p.val.2
  atom_iff p a := (f.atom_iff p.val.1 a).trans (p.property.symm ▸ (g.atom_iff p.val.2 a).symm)
  forth h := h.2
  back := by
    intro p v hv
    have he : P.rel (f p.val.1) (g v) := p.property.symm ▸ g.forth hv
    obtain ⟨w, hw, heq⟩ := f.back he
    exact ⟨⟨(w, v), heq⟩, ⟨hw, hv⟩, rfl⟩

/-- The projection diagram commutes as bounded morphisms. -/
theorem fibered_comp_eq (f : BoundedMorphism M P) (g : BoundedMorphism N P)
    (hworlds : Nonempty (FiberWorlds f g)) :
    f.comp (fiberedFst f g hworlds) = g.comp (fiberedSnd f g hworlds) :=
  BoundedMorphism.ext _ _ fun p => p.property

/-- Every compatible pair of successors must be realized by one successor in the domain,
not by two independently chosen successors. -/
def HasJointBack (f : BoundedMorphism M P) (g : BoundedMorphism N P)
    (a : BoundedMorphism D M) (b : BoundedMorphism D N) : Prop :=
  ∀ (z : Z) (q : FiberWorlds f g),
    M.rel (a z) q.val.1 → N.rel (b z) q.val.2 →
      ∃ z', D.rel z z' ∧ a z' = q.val.1 ∧ b z' = q.val.2

/-- The pair of commuting maps is a bounded morphism into the fibered model if their back
conditions can be realized jointly. -/
def fiberedLift (f : BoundedMorphism M P) (g : BoundedMorphism N P)
    (hworlds : Nonempty (FiberWorlds f g)) (a : BoundedMorphism D M) (b : BoundedMorphism D N)
    (comm : ∀ z, f (a z) = g (b z)) (hback : HasJointBack f g a b) :
    BoundedMorphism D (fiberedModel f g hworlds) where
  toFun z := ⟨(a z, b z), comm z⟩
  atom_iff := a.atom_iff
  forth h := ⟨a.forth h, b.forth h⟩
  back := by
    intro z q h
    obtain ⟨z', hz', ha, hb⟩ := hback z q h.1 h.2
    exact ⟨z', hz', Subtype.ext (Prod.ext ha hb)⟩

/-- The two coordinate functions determine a bounded morphism into the fibered model. -/
theorem fiberedLift_ext (f : BoundedMorphism M P) (g : BoundedMorphism N P)
    (hworlds : Nonempty (FiberWorlds f g)) (a b : BoundedMorphism D (fiberedModel f g hworlds))
    (ha : ∀ z, (a z).val.1 = (b z).val.1) (hb : ∀ z, (a z).val.2 = (b z).val.2) : a = b :=
  BoundedMorphism.ext a b fun z => Subtype.ext (Prod.ext (ha z) (hb z))

/-- A lift with the specified projections exists exactly when there is a joint back law.
Its world map is forced by the projections. -/
theorem exists_fiberedLift_iff (f : BoundedMorphism M P) (g : BoundedMorphism N P)
    (hworlds : Nonempty (FiberWorlds f g)) (a : BoundedMorphism D M) (b : BoundedMorphism D N)
    (comm : ∀ z, f (a z) = g (b z)) :
    (∃ lift : BoundedMorphism D (fiberedModel f g hworlds),
      (∀ z, (lift z).val.1 = a z) ∧ (∀ z, (lift z).val.2 = b z)) ↔ HasJointBack f g a b := by
  constructor
  · rintro ⟨lift, ha, hb⟩ z q h₁ h₂
    have he : (fiberedModel f g hworlds).rel (lift z) q :=
      ⟨(ha z).symm ▸ h₁, (hb z).symm ▸ h₂⟩
    obtain ⟨z', hz', eq⟩ := lift.back he
    exact ⟨z', hz', (ha z').symm.trans (congrArg (fun p => p.val.1) eq),
      (hb z').symm.trans (congrArg (fun p => p.val.2) eq)⟩
  · intro h
    exact ⟨fiberedLift f g hworlds a b comm h, fun _ => rfl, fun _ => rfl⟩

end Cslib.Modal.BoundedMorphism
