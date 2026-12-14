/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Bisimulation

/-!
# Quotienting a Kripke model by a bisimulation equivalence

The worlds of the quotient are equivalence classes. An edge between classes comes from an
edge between representatives, and equivalent worlds agree on atom valuations. Bisimulation
lets an edge out of a class be lifted from any chosen representative of that class. The class
projection is therefore a surjective bounded morphism.
-/

@[expose] public section

namespace Cslib.Modal.KripkeModel

universe u v

variable {W : Type u} {Atom : Type v}

/-- Build the model on classes of a supplied equivalence that is also a bisimulation. -/
def bisimulationQuotient (M : KripkeModel W Atom) (s : Setoid W)
    (h : Bisimulation M M s.r) : KripkeModel (Quotient s) Atom where
  nonempty_world := by
    obtain ⟨w⟩ := M.nonempty_world
    exact ⟨Quotient.mk s w⟩
  rel p q := ∃ w v, Quotient.mk s w = p ∧ Quotient.mk s v = q ∧ M.rel w v
  valuation q a := Quotient.lift (fun w => M.valuation w a)
    (fun _ _ hr => propext (h.atom_iff hr a)) q

/-- The quotient projection is a bounded morphism. For the back condition, use the source
bisimulation to replace the representative witnessing the edge by the specified source world. -/
def bisimulationQuotientProjection (M : KripkeModel W Atom) (s : Setoid W)
    (h : Bisimulation M M s.r) : BoundedMorphism M (M.bisimulationQuotient s h) where
  toFun := Quotient.mk s
  atom_iff _ _ := Iff.rfl
  forth := by
    intro w v hv
    exact ⟨w, v, rfl, rfl, hv⟩
  back := by
    intro w q hq
    obtain ⟨a, b, ha, hb, hab⟩ := hq
    obtain ⟨v, hv, hrel⟩ := h.forth (Quotient.exact ha) hab
    exact ⟨v, hv, (Quotient.sound hrel).symm.trans hb⟩

/-- Every quotient world has a representative. -/
theorem bisimulationQuotientProjection_surjective (M : KripkeModel W Atom) (s : Setoid W)
    (h : Bisimulation M M s.r) : Function.Surjective (M.bisimulationQuotientProjection s h) := by
  intro q
  exact Quotient.inductionOn q (fun w => ⟨w, rfl⟩)

/-- A formula has the same truth at a world and at its class in the quotient. -/
theorem bisimulationQuotient_satisfies_iff (M : KripkeModel W Atom) (s : Setoid W)
    (h : Bisimulation M M s.r) (w : W) (φ : Formula Atom) :
    M.Satisfies w φ ↔ (M.bisimulationQuotient s h).Satisfies (Quotient.mk s w) φ :=
  (M.bisimulationQuotientProjection s h).satisfies_iff φ w

/-- Global validity for the supplied valuation agrees with global validity for the inherited
quotient valuation. This does not compare validity over all valuations on the frames. -/
theorem bisimulationQuotient_valid_iff (M : KripkeModel W Atom) (s : Setoid W)
    (h : Bisimulation M M s.r) (φ : Formula Atom) :
    M.Valid φ ↔ (M.bisimulationQuotient s h).Valid φ :=
  (M.bisimulationQuotientProjection s h).valid_iff_of_surjective
    (M.bisimulationQuotientProjection_surjective s h) φ

end Cslib.Modal.KripkeModel
