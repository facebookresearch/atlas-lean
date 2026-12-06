/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.EarthScience.PorousEnergyPorts

namespace FluidDynamics.FiniteVolumeInventoryWanted

open scoped BigOperators

/-- **Inventory of a nonperiodic finite-volume scheme.** For positive cell widths and a
positive time step, a conservative explicit update with shared signed face fluxes and
cellwise reaction rates changes the width-weighted inventory by the time step times the
net boundary inflow plus the width-weighted reaction total. The left and right faces of
cell `i` are `i.castSucc` and `i.succ`; the boundary faces are `0` and `Fin.last n`.

This is the ledger `EarthScience.stock_add_mul_wellCellRate` with common volume one,
cell amounts `width i * u i`, and well rates `width i * r i`.

Source: University of Münster, *Numerical Methods I*, Chapter 2, §2.2, upwind schemes,
https://www.uni-muenster.de/imperia/md/content/physik_tp/lectures/ws2016-2017/num_methods_i/advection.pdf.
-/
theorem_wanted nonperiodic_inventory_balance {n : ℕ} (width u uPlus r : Fin n → ℝ)
    (F : Fin (n + 1) → ℝ) (dt : ℝ) (hwidth : ∀ i, 0 < width i) (hdt : 0 < dt)
    (hstep : ∀ i, uPlus i = u i - dt / width i * (F i.succ - F i.castSucc) + dt * r i) :
    (∑ i, width i * uPlus i) - (∑ i, width i * u i) =
      dt * (F 0 - F (Fin.last n)) + dt * ∑ i, width i * r i

end FluidDynamics.FiniteVolumeInventoryWanted
