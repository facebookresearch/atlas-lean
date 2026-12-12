/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import Mathlib.Topology.Connected.Basic

/-! # The zeroth law of black hole mechanics -/

@[expose] public section

open Set Filter Topology Matrix Real
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- **Zeroth law of black hole mechanics (Bardeen–Carter–Hawking 1973).** Let `g` be a smooth
Lorentzian metric on an open set `U ⊆ ℝ⁴` whose Einstein tensor `G = 8π T` satisfies the dominant
energy condition (`bhDominantEnergy`; positive rescaling by `8π` does not affect it). Let
`H = {Φ = 0} ∩ U` be a connected Killing horizon of a Killing field `K` (`bhIsKillingHorizon`:
`K` is null and normal to the null hypersurface `H`), and let `κ` be its surface gravity,
`Kᵛ ∇ᵥ Kᵘ = κ Kᵘ` on `H`. Then `κ` is constant on `H`. In particular the surface gravity of the
event horizon of a stationary black hole obeying the dominant energy condition is constant
whenever the horizon is a Killing horizon, as the rigidity theorem guarantees for analytic
vacuum black holes.

Sources: J. M. Bardeen, B. Carter and S. W. Hawking, The four laws of black hole mechanics,
Comm. Math. Phys. 31 (1973), 161–170; R. M. Wald, *General Relativity*, University of Chicago
Press, 1984, Chapter 12. -/
public theorem_wanted zeroth_law_black_hole_mechanics
    (U : Set (Fin 4 → ℝ)) (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hg : bhIsSmoothLorentzianOn g U)
    (hDEC : ∀ x ∈ U, bhDominantEnergy (g x) (bhCoordEinstein g x))
    (K : (Fin 4 → ℝ) → Fin 4 → ℝ) (hK : ∀ i, ContDiffOn ℝ ∞ (fun x => K x i) U)
    (Φ : (Fin 4 → ℝ) → ℝ) (hKH : bhIsKillingHorizon g U K Φ)
    (hconn : IsConnected {x ∈ U | Φ x = 0})
    (κ : (Fin 4 → ℝ) → ℝ) (hκ : bhSurfaceGravity g U K Φ κ) :
    ∃ κ₀ : ℝ, ∀ x ∈ U, Φ x = 0 → κ x = κ₀

end WantedExt.Physics.BlackHoles
