/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.FixedPoints

/-!
# Extremal pairs of alternating antitone maps

Two order-reversing maps have monotone composites and exchange their least and greatest
fixed points. For a single antitone map, the two extremal fixed points of its square
are exchanged by the map. They coincide exactly when there is no nontrivial two-cycle.
-/

@[expose] public section

namespace OrderHom

/-- A round trip through two antitone maps is monotone. -/
def antitoneRoundTrip {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} {g : β → α} (hf : Antitone f) (hg : Antitone g) : α →o α where
  toFun x := g (f x)
  monotone' := fun _ _ h => hg (hf h)

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- The least fixed point on the first lattice maps to the greatest on the second. -/
theorem map_lfp_antitoneRoundTrip {f : α → β} {g : β → α} (hf : Antitone f) (hg : Antitone g) :
    f (antitoneRoundTrip hf hg).lfp = (antitoneRoundTrip hg hf).gfp := by
  let A := antitoneRoundTrip hf hg
  let B := antitoneRoundTrip hg hf
  change f A.lfp = B.gfp
  have forwardFixed : B (f A.lfp) = f A.lfp := congrArg f A.map_lfp
  have backwardFixed : A (g B.gfp) = g B.gfp := congrArg g B.map_gfp
  apply le_antisymm
  · exact B.le_gfp forwardFixed.ge
  · calc
      B.gfp = f (g B.gfp) := B.map_gfp.symm
      _ ≤ f A.lfp := hf (A.lfp_le backwardFixed.le)

/-- The greatest fixed point on the first lattice maps to the least on the second. -/
theorem map_gfp_antitoneRoundTrip {f : α → β} {g : β → α} (hf : Antitone f) (hg : Antitone g) :
    f (antitoneRoundTrip hf hg).gfp = (antitoneRoundTrip hg hf).lfp := by
  calc
    f (antitoneRoundTrip hf hg).gfp = f (g (antitoneRoundTrip hg hf).lfp) :=
      congrArg f (map_lfp_antitoneRoundTrip hg hf).symm
    _ = (antitoneRoundTrip hg hf).lfp := (antitoneRoundTrip hg hf).map_lfp

/-- Every solution of `y = f x`, `x = g y` lies between the two extremal solutions,
with the order of the second coordinate reversed. -/
theorem antitoneRoundTrip_bounds {f : α → β} {g : β → α} (hf : Antitone f) (hg : Antitone g)
    {x : α} {y : β} (hy : f x = y) (hx : g y = x) :
    (antitoneRoundTrip hf hg).lfp ≤ x ∧ x ≤ (antitoneRoundTrip hf hg).gfp ∧
      (antitoneRoundTrip hg hf).lfp ≤ y ∧ y ≤ (antitoneRoundTrip hg hf).gfp := by
  have fx : antitoneRoundTrip hf hg x = x := (congrArg g hy).trans hx
  have fy : antitoneRoundTrip hg hf y = y := (congrArg f hx).trans hy
  exact ⟨(antitoneRoundTrip hf hg).lfp_le fx.le, (antitoneRoundTrip hf hg).le_gfp fx.ge,
    (antitoneRoundTrip hg hf).lfp_le fy.le, (antitoneRoundTrip hg hf).le_gfp fy.ge⟩

/-- The extremal fixed points of an antitone square coincide exactly when every
point fixed after two steps is already fixed after one. -/
theorem antitoneSquare_lfp_eq_gfp_iff {f : α → α} (hf : Antitone f) :
    (antitoneRoundTrip hf hf).lfp = (antitoneRoundTrip hf hf).gfp ↔
      ∀ x, f (f x) = x → f x = x := by
  let A := antitoneRoundTrip hf hf
  change A.lfp = A.gfp ↔ _
  constructor
  · intro eq x fixed
    have xeq : x = A.lfp := le_antisymm ((A.le_gfp fixed.ge).trans eq.ge) (A.lfp_le fixed.le)
    rw [xeq]
    exact (map_lfp_antitoneRoundTrip hf hf).trans eq.symm
  · intro oneStep
    exact (oneStep A.lfp A.map_lfp).symm.trans (map_lfp_antitoneRoundTrip hf hf)

/-- In the absence of nontrivial two-cycles an antitone endomap has a unique fixed point. -/
theorem existsUnique_fixedPoint_of_no_twoCycle {f : α → α} (hf : Antitone f)
    (oneStep : ∀ x, f (f x) = x → f x = x) : ∃! x, f x = x := by
  let A := antitoneRoundTrip hf hf
  have eq := (antitoneSquare_lfp_eq_gfp_iff hf).mpr oneStep
  refine ⟨A.lfp, oneStep A.lfp A.map_lfp, fun x h => ?_⟩
  have fixed : A x = x := (congrArg f h).trans h
  exact le_antisymm ((A.le_gfp fixed.ge).trans eq.ge) (A.lfp_le fixed.le)

end OrderHom
