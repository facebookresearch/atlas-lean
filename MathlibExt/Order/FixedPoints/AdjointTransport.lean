/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.FixedPoints

/-!
# Transporting fixed points along adjoints

A left adjoint carries a least fixed point to a least fixed point when it commutes with the
two monotone operators. Dually, a right adjoint carries a greatest fixed point to a greatest
fixed point. An inequality in the commuting square suffices for a one-sided bound. The
complete lattices may differ, and neither operator needs to preserve directed suprema.
-/

@[expose] public section

namespace GaloisConnection

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]
  {l : α → β} {u : β → α}

/-- A lax square for a left adjoint gives an upper bound on the image of the least fixed point. -/
theorem l_lfp_le_of_lax (gc : GaloisConnection l u) (F : α →o α) (G : β →o β)
    (step : ∀ x, l (F x) ≤ G (l x)) : l F.lfp ≤ G.lfp := by
  apply (gc _ _).mpr
  apply F.lfp_le
  apply (gc _ _).mp
  calc
    l (F (u G.lfp)) ≤ G (l (u G.lfp)) := step _
    _ ≤ G G.lfp := G.mono (gc.l_u_le _)
    _ = G.lfp := G.map_lfp

/-- A lax square for a right adjoint gives a lower bound on the image of the greatest fixed
point. -/
theorem gfp_le_u_gfp_of_lax (gc : GaloisConnection l u) (F : α →o α) (G : β →o β)
    (step : ∀ y, F (u y) ≤ u (G y)) : F.gfp ≤ u G.gfp := by
  apply (gc _ _).mp
  apply G.le_gfp
  apply (gc _ _).mpr
  calc
    F.gfp = F F.gfp := F.map_gfp.symm
    _ ≤ F (u (l F.gfp)) := F.mono (gc.le_u_l _)
    _ ≤ u (G (l F.gfp)) := step _

/-- A left adjoint intertwining two monotone maps preserves their least fixed points. -/
theorem l_lfp_eq_of_commute (gc : GaloisConnection l u) (F : α →o α) (G : β →o β)
    (comm : ∀ x, l (F x) = G (l x)) : l F.lfp = G.lfp := by
  apply le_antisymm (gc.l_lfp_le_of_lax F G fun x => (comm x).le)
  apply G.lfp_le_fixed
  rw [← comm, F.map_lfp]

/-- A right adjoint intertwining two monotone maps preserves their greatest fixed points. -/
theorem u_gfp_eq_of_commute (gc : GaloisConnection l u) (F : α →o α) (G : β →o β)
    (comm : ∀ y, u (G y) = F (u y)) : u G.gfp = F.gfp := by
  apply le_antisymm _ (gc.gfp_le_u_gfp_of_lax F G fun y => (comm y).ge)
  apply F.le_gfp
  rw [← comm, G.map_gfp]

end GaloisConnection
