/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.FixedPoints

/-!
# Fixed points of alternating compositions

For monotone maps `f : α →o β` and `g : β →o α`, each takes fixed points of one composite
to fixed points of the other. The two maps are inverses on those fixed points, even when
not inverses on the ambient types. For a post-fixed seed, `f` takes the least fixed point
above the seed to the least fixed point above its image. A pre-fixed seed gives the dual
result for the greatest fixed points below the seeds.
-/

@[expose] public section

namespace OrderHom

section Preorder

variable {α β : Type*} [Preorder α] [Preorder β]

/-- The maps `f` and `g` restrict to inverse order isomorphisms on the two fixed-point sets. -/
def fixedPointsAlternatingIso (f : α →o β) (g : β →o α) :
    Function.fixedPoints (g.comp f) ≃o Function.fixedPoints (f.comp g) where
  toFun x := ⟨f x, congrArg f x.property⟩
  invFun y := ⟨g y, congrArg g y.property⟩
  left_inv x := Subtype.ext x.property
  right_inv y := Subtype.ext y.property
  map_rel_iff' := by
    intro x y
    change f (x : α) ≤ f (y : α) ↔ (x : α) ≤ (y : α)
    constructor
    · intro h
      have hx : g (f x) = (x : α) := x.property
      have hy : g (f y) = (y : α) := y.property
      simpa only [hx, hy] using g.mono h
    · exact fun h => f.mono h

end Preorder

section CompleteLattice

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- For a post-fixed seed, applying `f` to the next fixed point of `g ∘ f` gives the next
fixed point of `f ∘ g` above the image seed. -/
theorem map_nextFixed_alternating (f : α →o β) (g : β →o α)
    (x : α) (hx : x ≤ (g.comp f) x) :
    f ((g.comp f).nextFixed x hx : α) = ((f.comp g).nextFixed (f x) (f.mono hx) : β) := by
  let e := fixedPointsAlternatingIso f g
  let sx := (g.comp f).nextFixed x hx
  let sy := (f.comp g).nextFixed (f x) (f.mono hx)
  have pullback : x ≤ (e.symm sy : α) :=
    hx.trans (g.mono ((f.comp g).le_nextFixed (f.mono hx)))
  apply le_antisymm
  · calc
      f (sx : α) ≤ f (e.symm sy : α) :=
        f.mono ((g.comp f).nextFixed_le hx (y := e.symm sy) pullback)
      _ = (sy : β) := sy.property
  · exact (f.comp g).nextFixed_le (f.mono hx) (y := e sx)
      (f.mono ((g.comp f).le_nextFixed hx))

/-- For a pre-fixed seed, applying `f` to the previous fixed point of `g ∘ f` gives the
previous fixed point of `f ∘ g` below the image seed. -/
theorem map_prevFixed_alternating (f : α →o β) (g : β →o α)
    (x : α) (hx : (g.comp f) x ≤ x) :
    f ((g.comp f).prevFixed x hx : α) = ((f.comp g).prevFixed (f x) (f.mono hx) : β) := by
  let e := fixedPointsAlternatingIso f g
  let sx := (g.comp f).prevFixed x hx
  let sy := (f.comp g).prevFixed (f x) (f.mono hx)
  have pullback : (e.symm sy : α) ≤ x :=
    (g.mono ((f.comp g).prevFixed_le (f.mono hx))).trans hx
  apply le_antisymm
  · exact (f.comp g).le_prevFixed (f.mono hx) (y := e sx)
      (f.mono ((g.comp f).prevFixed_le hx))
  · calc
      (sy : β) = f (e.symm sy : α) := sy.property.symm
      _ ≤ f (sx : α) := f.mono ((g.comp f).le_prevFixed hx (y := e.symm sy) pullback)

end CompleteLattice

end OrderHom
