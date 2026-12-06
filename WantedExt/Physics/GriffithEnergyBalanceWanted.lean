/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The Griffith energy balance for brittle fracture -/

open Set

namespace WantedExt.Physics

open Real

/-- Consider a linear elastic plate of unit thickness with Young's modulus `E > 0` and surface
energy `γ > 0` per unit area, containing a crack of length `a` and loaded in plane stress by a
remote tensile stress `σ` normal to the crack. In Griffith's energy model, opening the crack
releases the strain energy `U a σ = -π * σ ^ 2 * a ^ 2 / (2 * E)`, creating its two faces costs
the surface energy `S a = 2 * γ * a`, and the total energy is `Π a σ = S a + U a σ`. Then:

1. for fixed `σ ≠ 0`, `Π · σ` is concave on `ℝ` and is maximized, uniquely, at the critical length
   `a_c = 2 * E * γ / (π * σ ^ 2)`; it is strictly increasing on `(-∞, a_c]` and strictly
   decreasing on `[a_c, ∞)`, so for `a < a_c` a small extension raises `Π` and for `a ≥ a_c` every
   extension lowers it;
2. for fixed `a > 0` and `σ > 0`, every extension of the crack lowers `Π` if and only if `σ` is at
   least the fracture stress `σ_f = √(2 * E * γ / (π * a))`;
3. the strain energy release rate is `G = -dU/da = π * σ ^ 2 * a / E`, and `G ≥ 2 * γ` if and only
   if `σ ≥ σ_f`, for `a > 0` and `σ > 0`.

The criterion concerns a single crack in a homogeneous brittle solid.

Source: D. Roylance, [*Introduction to Fracture Mechanics*][roylance], course module, Department of
Materials Science and Engineering, MIT (2001), "The energy-balance approach" (pp. 2–5) and "The
stress intensity approach".

[roylance]: http://web.mit.edu/course/3/3.11/www/modules/frac.pdf -/
public theorem_wanted griffith_energy_balance {E γ : ℝ} (hE : 0 < E) (hγ : 0 < γ) :
    let U : ℝ → ℝ → ℝ := fun a σ => -(π * σ ^ 2 * a ^ 2) / (2 * E)
    let Pi : ℝ → ℝ → ℝ := fun a σ => 2 * γ * a + U a σ
    (∀ σ : ℝ, σ ≠ 0 →
      ConcaveOn ℝ univ (fun a => Pi a σ) ∧
      (∀ a : ℝ, Pi a σ ≤ Pi (2 * E * γ / (π * σ ^ 2)) σ ∧
        (Pi a σ = Pi (2 * E * γ / (π * σ ^ 2)) σ ↔ a = 2 * E * γ / (π * σ ^ 2))) ∧
      StrictMonoOn (fun a => Pi a σ) (Iic (2 * E * γ / (π * σ ^ 2))) ∧
      StrictAntiOn (fun a => Pi a σ) (Ici (2 * E * γ / (π * σ ^ 2)))) ∧
    (∀ a σ : ℝ, 0 < a → 0 < σ →
      ((∀ a' : ℝ, a < a' → Pi a' σ < Pi a σ) ↔ √(2 * E * γ / (π * a)) ≤ σ) ∧
      (-deriv (fun a' => U a' σ) a = π * σ ^ 2 * a / E) ∧
      (2 * γ ≤ π * σ ^ 2 * a / E ↔ √(2 * E * γ / (π * a)) ≤ σ))

end WantedExt.Physics
