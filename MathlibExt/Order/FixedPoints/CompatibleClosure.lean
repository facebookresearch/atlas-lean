/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.FixedPoints

/-!
# Coinduction up to a compatible closure

Let `f` be a monotone map on a complete lattice. A monotone closure `c` is compatible with
`f` when `c (f x) ≤ f (c x)` at each `x`. An element post-fixed by `f ∘ c` then lies below
the greatest fixed point of `f`: applying `c` yields an ordinary post-fixed point. In
particular, inserting that closure before `f` does not change the greatest fixed point.
-/

@[expose] public section

namespace OrderHom

variable {α : Type*} [CompleteLattice α]

/-- A compatible monotone map takes the greatest fixed point below itself. No closure laws
are needed for this direction. -/
theorem map_gfp_le_of_compatible (f c : α →o α) (compat : ∀ x, c (f x) ≤ f (c x)) :
    c f.gfp ≤ f.gfp := by
  apply f.le_gfp
  calc
    c f.gfp = c (f f.gfp) := congrArg c f.map_gfp.symm
    _ ≤ f (c f.gfp) := compat _

/-- Applying a compatible, idempotent-up-to-inequality map to an up-to post-fixed point
produces an ordinary post-fixed point. Extensivity is not needed for this bound. -/
theorem apply_le_gfp_of_postfixed_upto (f c : α →o α)
    (compat : ∀ x, c (f x) ≤ f (c x)) (idem_le : ∀ x, c (c x) ≤ c x)
    {x : α} (postfixed : x ≤ f (c x)) : c x ≤ f.gfp := by
  apply f.le_gfp
  calc
    c x ≤ c (f (c x)) := c.mono postfixed
    _ ≤ f (c (c x)) := compat _
    _ ≤ f (c x) := f.mono (idem_le x)

/-- Placing a compatible closure before a monotone update preserves its greatest fixed
point. The closure laws are given as inequalities to keep the hypotheses explicit. -/
theorem gfp_comp_of_compatible_closure (f c : α →o α)
    (compat : ∀ x, c (f x) ≤ f (c x)) (extensive : ∀ x, x ≤ c x)
    (idem_le : ∀ x, c (c x) ≤ c x) : (f.comp c).gfp = f.gfp := by
  apply le_antisymm
  · exact (extensive _).trans
      (apply_le_gfp_of_postfixed_upto f c compat idem_le (f.comp c).map_gfp.ge)
  · apply (f.comp c).le_gfp
    change f.gfp ≤ f (c f.gfp)
    exact f.map_gfp.ge.trans (f.mono (extensive _))

end OrderHom
