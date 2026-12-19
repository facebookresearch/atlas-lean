/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Bertrand's theorem on closed central-force orbits -/

namespace WantedExt.Physics.CelestialMechanics

open Real WantedExt.Physics.AstrophysicalFluids

@[expose] public section

/-- `(x, v)` is a solution of the central-force problem `ẍ = -V'(|x|) x/|x|` in `ℝ³` with unit
mass: for all real `t`, `x t ≠ 0`, `ẋ = v` and `v̇ = -(V'(|x|)/|x|) x`. -/
def cmCentralSolves (V : ℝ → ℝ) (x v : ℝ → fluidE3) : Prop :=
  ∀ t : ℝ, x t ≠ 0 ∧ HasDerivAt x (v t) t ∧
    HasDerivAt v (-(deriv V ‖x t‖ / ‖x t‖) • x t) t

end

/-- **Bertrand's theorem.** Let `V` be `C³` on `(0, ∞)`. Call a solution of the central-force
problem (`cmCentralSolves`) bounded if `|x(t)|` stays in a compact subinterval of `(0, ∞)`,
circular if `|x(t)|` is constant, and closed if it is periodic. Suppose some bounded noncircular
orbit exists and every bounded orbit is closed. Then, up to an additive constant, `V(r) = -k/r` or
`V(r) = k r²` for some `k > 0`. Conversely, for these potentials every bounded orbit is closed,
and every bounded noncircular orbit, with energy `E = ½|v|² + V(|x|)`, angular momentum
`M = |x × v|`, pericentre `r_min` and apocentre `r_max`, has apsidal angle
`Φ = ∫_{r_min}^{r_max} M dr / (r² √(2(E - V(r)) - M²/r²))` equal to `π` (Kepler) and `π/2`
(harmonic).

Sources: J. Bertrand, "Théorème relatif au mouvement d'un point attiré vers un centre fixe",
Comptes Rendus de l'Académie des Sciences 77 (1873), 849–853; V. I. Arnold, *Mathematical
Methods of Classical Mechanics*, 2nd ed., Graduate Texts in Mathematics 60, Springer (1989),
doi:10.1007/978-1-4757-2063-1, Ch. 2. -/
public theorem_wanted bertrand_closed_orbits :
    let Bounded : (ℝ → fluidE3) → Prop := fun x =>
      ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ ∀ t, r₁ ≤ ‖x t‖ ∧ ‖x t‖ ≤ r₂
    let Circular : (ℝ → fluidE3) → Prop := fun x => ∀ t, ‖x t‖ = ‖x 0‖
    let Closed : (ℝ → fluidE3) → Prop := fun x => ∃ T : ℝ, 0 < T ∧ Function.Periodic x T
    let Apsidal : (ℝ → ℝ) → (ℝ → fluidE3) → (ℝ → fluidE3) → ℝ := fun V x v =>
      let E := ‖v 0‖ ^ 2 / 2 + V ‖x 0‖
      let M := ‖fluidCross (x 0) (v 0)‖
      let rmin := sInf (Set.range fun t => ‖x t‖)
      let rmax := sSup (Set.range fun t => ‖x t‖)
      ∫ r in rmin..rmax, M / (r ^ 2 * Real.sqrt (2 * (E - V r) - M ^ 2 / r ^ 2))
    (∀ V : ℝ → ℝ, ContDiffOn ℝ 3 V (Set.Ioi 0) →
      (∃ x v, cmCentralSolves V x v ∧ Bounded x ∧ ¬ Circular x) →
      (∀ x v, cmCentralSolves V x v → Bounded x → Closed x) →
      ∃ k C : ℝ, 0 < k ∧
        ((∀ r : ℝ, 0 < r → V r = -(k / r) + C) ∨ (∀ r : ℝ, 0 < r → V r = k * r ^ 2 + C))) ∧
    (∀ k C : ℝ, 0 < k →
      let VK : ℝ → ℝ := fun r => -(k / r) + C
      let VH : ℝ → ℝ := fun r => k * r ^ 2 + C
      (∀ x v, cmCentralSolves VK x v → Bounded x → Closed x) ∧
      (∀ x v, cmCentralSolves VH x v → Bounded x → Closed x) ∧
      (∀ x v, cmCentralSolves VK x v → Bounded x → ¬ Circular x → Apsidal VK x v = π) ∧
      (∀ x v, cmCentralSolves VH x v → Bounded x → ¬ Circular x → Apsidal VH x v = π / 2))

end WantedExt.Physics.CelestialMechanics
