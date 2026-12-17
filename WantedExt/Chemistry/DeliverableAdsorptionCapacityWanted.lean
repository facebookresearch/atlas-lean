/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Adsorption.DeliverableAdsorptionCapacity

namespace WantedExt.Chemistry

open Domains.Chemistry.Adsorption.DeliverableAdsorptionCapacity

/-- Deliverable adsorption capacity is equilibrium uptake at charging minus residual uptake at
discharge, for `0 ≤ p_min < p_max`. At a common temperature `T` this is
`q p_max T - q p_min T`; a temperature–pressure swing uses `T₁` at charging and `T₂` at discharge.
A nondecreasing isotherm on nonnegative pressures gives nonnegative isothermal capacity.
The residual `q p_min T` stays adsorbed and is unavailable for delivery.
The formulas use one equilibrium uptake function throughout, with the
same convention (total or excess) at both endpoints. Physical absolute temperatures are positive;
the algebraic statements hold for every real temperature.

Source: L. Zhang et al., *Fundamentals of hydrogen storage in nanoporous materials*,
*Progress in Energy* 4 (2022), 042013, §3.1.2 (usable capacity),
https://doi.org/10.1088/2516-1083/ac8d44. -/
theorem_wanted deliverableAdsorptionCapacity (q : ℝ → ℝ → ℝ)
    (p_max p_min T T₁ T₂ : ℝ) (hmin : 0 ≤ p_min) (hp : p_min < p_max) :
    isothermalDeliverableCapacity q p_max p_min T = q p_max T - q p_min T ∧
      swingDeliverableCapacity q p_max T₁ p_min T₂ = q p_max T₁ - q p_min T₂ ∧
      (MonotoneOn (fun p => q p T) (Set.Ici 0) →
        0 ≤ isothermalDeliverableCapacity q p_max p_min T)

end WantedExt.Chemistry
