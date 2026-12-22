/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.FixedPoints

/-!
# Decomposing simultaneous fixed points

The two-component Bekič decomposition solves the second equation with the first coordinate
held fixed. Substitute the extremal response into the first equation, solve that reduced
equation, and then evaluate the response at its solution. This gives the least or greatest
fixed point of the pair without any continuity or iteration assumption.
-/

@[expose] public section

namespace OrderHom.Simultaneous

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- The second equation with the first coordinate held fixed. -/
def secondFiber (G : α × β →o β) (x : α) : β →o β :=
  ⟨fun y => G (x, y), fun _ _ h => G.mono ⟨le_rfl, h⟩⟩

/-- The least solution of the second equation, as a monotone function of the first coordinate. -/
def leastResponse (G : α × β →o β) : α →o β :=
  ⟨fun x => (secondFiber G x).lfp, fun _ _ h =>
    OrderHom.lfp.mono (fun y => G.mono ⟨h, le_rfl (a := y)⟩)⟩

/-- The greatest solution of the second equation, monotone in the first coordinate. -/
def greatestResponse (G : α × β →o β) : α →o β :=
  ⟨fun x => (secondFiber G x).gfp, fun _ _ h =>
    OrderHom.gfp.mono (fun y => G.mono ⟨h, le_rfl (a := y)⟩)⟩

/-- Substitute a monotone response into the first equation. -/
def withRight (F : α × β →o α) (response : α →o β) : α →o α :=
  F.comp (OrderHom.id.prod response)

/-- The simultaneous least fixed point is the least reduced solution and its least response. -/
theorem lfp_prod (F : α × β →o α) (G : α × β →o β) :
    (F.prod G).lfp = ((withRight F (leastResponse G)).lfp,
      leastResponse G (withRight F (leastResponse G)).lfp) := by
  let R := leastResponse G
  let H := withRight F R
  let x := H.lfp
  change (F.prod G).lfp = (x, R x)
  have hfixed : (F.prod G) (x, R x) = (x, R x) :=
    Prod.ext H.map_lfp (secondFiber G x).map_lfp
  refine le_antisymm ((F.prod G).lfp_le_fixed hfixed) ((F.prod G).le_lfp ?_)
  rintro ⟨a, b⟩ h
  have hr : R a ≤ b := (secondFiber G a).lfp_le h.2
  have ha : x ≤ a := H.lfp_le ((F.mono (show (a, R a) ≤ (a, b) from ⟨le_rfl, hr⟩)).trans h.1)
  exact ⟨ha, (R.mono ha).trans hr⟩

/-- The simultaneous greatest fixed point is the greatest reduced solution and response. -/
theorem gfp_prod (F : α × β →o α) (G : α × β →o β) :
    (F.prod G).gfp = ((withRight F (greatestResponse G)).gfp,
      greatestResponse G (withRight F (greatestResponse G)).gfp) := by
  let R := greatestResponse G
  let H := withRight F R
  let x := H.gfp
  change (F.prod G).gfp = (x, R x)
  have hfixed : (F.prod G) (x, R x) = (x, R x) :=
    Prod.ext H.map_gfp (secondFiber G x).map_gfp
  refine le_antisymm ((F.prod G).gfp_le ?_) ((F.prod G).le_gfp hfixed.ge)
  rintro ⟨a, b⟩ h
  have hr : b ≤ R a := (secondFiber G a).le_gfp h.2
  have ha : a ≤ x := H.le_gfp (h.1.trans (F.mono (show (a, b) ≤ (a, R a) from ⟨le_rfl, hr⟩)))
  exact ⟨ha, hr.trans (R.mono ha)⟩

end OrderHom.Simultaneous
