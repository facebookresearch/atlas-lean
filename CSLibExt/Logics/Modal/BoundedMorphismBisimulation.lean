/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Bisimulation

/-!
# Bounded morphisms and bisimulation relations

The graph of a function is a bisimulation exactly when the function satisfies the bounded
morphism conditions. Two bounded morphisms into a common target also define a bisimulation
by matching worlds with equal images. For a single morphism this gives its kernel relation.
Neither result requires a surjective map.
-/

@[expose] public section

namespace Cslib.Modal.BoundedMorphism

universe u v w x

variable {Atom : Type u} {W : Type v} {V : Type w} {U : Type x}
variable {M : KripkeModel W Atom} {N : KripkeModel V Atom} {P : KripkeModel U Atom}

/-- The graph relation of a bounded morphism is a bisimulation. -/
theorem graph_bisimulation (f : BoundedMorphism M N) :
    Bisimulation M N (fun w v => f w = v) where
  atom_iff := by
    rintro w _ rfl a
    exact f.atom_iff w a
  forth := by
    rintro _ _ w' rfl hw
    exact ⟨f w', f.forth hw, rfl⟩
  back := by
    rintro _ _ _ rfl hv
    exact f.back hv

/-- If the graph of a function is a bisimulation, that function is a bounded morphism. -/
def ofGraphBisimulation (f : W → V) (h : Bisimulation M N (fun w v => f w = v)) :
    BoundedMorphism M N where
  toFun := f
  atom_iff _ a := h.atom_iff rfl a
  forth := by
    intro w w' hw
    obtain ⟨v', hv, rfl⟩ := h.forth (v := f w) rfl hw
    exact hv
  back := by
    intro w v' hv
    exact h.back (w := w) rfl hv

/-- Equal images under two bounded morphisms to a common target relate their source worlds
by a bisimulation. The two source carriers may differ. -/
theorem equalImage_bisimulation (f : BoundedMorphism M P) (g : BoundedMorphism N P) :
    Bisimulation M N (fun w v => f w = g v) where
  atom_iff := by
    intro w v he a
    exact (f.atom_iff w a).trans (he ▸ (g.atom_iff v a).symm)
  forth := by
    intro w v w' he hw
    have hs : P.rel (g v) (f w') := he ▸ f.forth hw
    obtain ⟨v', hv, he'⟩ := g.back hs
    exact ⟨v', hv, he'.symm⟩
  back := by
    intro w v v' he hv
    have hs : P.rel (f w) (g v') := he.symm ▸ g.forth hv
    exact f.back hs

/-- The kernel of a bounded morphism, relating worlds with the same image, is a bisimulation
on the source model. -/
theorem kernel_bisimulation (f : BoundedMorphism M P) :
    Bisimulation M M (fun w w' => f w = f w') :=
  f.equalImage_bisimulation f

end Cslib.Modal.BoundedMorphism
