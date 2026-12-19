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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Kompaneets equation: photon conservation, H-theorem and Bose–Einstein equilibria -/

open Filter Topology MeasureTheory

namespace WantedExt.Physics.RadiativeTransfer

open WantedExt.Physics.AstrophysicalFluids

/-- **Kompaneets equation.** In the Compton parameter `y` and `x = hν/kTₑ`, the photon occupation
number obeys `∂_y n = x⁻² ∂ₓ[x⁴(∂ₓn + n + n²)]` (`radKompaneetsOp`, flux `radKompaneetsFlux`).
Let `n(x, y) > 0` be `C²` on `x > 0`, solve this equation, have flux `j` and the boundary
term `j (ln(n/(1+n)) + x)` vanishing as `x → 0⁺` and `x → ∞` for every `y`, and have the integrands
below together with their `y`-derivatives
dominated by `y`-independent integrable functions on `x > 0`. Then

* the photon number `∫₀^∞ x² n dx` is independent of `y`;
* `𝓕[n] = ∫₀^∞ x² [n ln n - (1 + n) ln(1 + n) + xn] dx` satisfies
  `d𝓕/dy = -∫₀^∞ x⁴(∂ₓn + n + n²)² / (n(1 + n)) dx ≤ 0`;
* a positive `C²` function `n` on `x > 0` is a stationary solution (`K[n] = 0`) with flux
  vanishing as `x → 0⁺` iff `n(x) = 1/(e^(x + μ) - 1)` for some `μ ≥ 0`.

The derivation of the equation from the Compton kinetic equation to leading order in
`kTₑ/mₑc²` and `hν/mₑc²` is not stated here.

Sources: A. S. Kompaneets, "The establishment of thermal equilibrium between quanta and
electrons", Soviet Physics JETP 4 (1957), 730–737; G. B. Rybicki and A. P. Lightman,
*Radiative Processes in Astrophysics*, Wiley (1979), ISBN 0-471-82759-2, Ch. 7. -/
public theorem_wanted kompaneets_comptonization :
    let Fdens : ℝ → ℝ → ℝ := fun x v =>
      x ^ 2 * (v * Real.log v - (1 + v) * Real.log (1 + v) + x * v)
    (∀ n : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 2 (fun z : ℝ × ℝ => n z.1 z.2) (Set.Ioi 0 ×ˢ Set.univ) →
      (∀ x y, 0 < x → 0 < n x y) →
      (∀ x y, 0 < x → deriv (fun s => n x s) y = radKompaneetsOp (fun z => n z y) x) →
      (∀ y, Tendsto (fun x => radKompaneetsFlux (fun z => n z y) x) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun x => radKompaneetsFlux (fun z => n z y) x) atTop (𝓝 0)) →
      (∀ y, Tendsto (fun x => radKompaneetsFlux (fun z => n z y) x *
          (Real.log (n x y / (1 + n x y)) + x)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun x => radKompaneetsFlux (fun z => n z y) x *
          (Real.log (n x y / (1 + n x y)) + x)) atTop (𝓝 0)) →
      (∃ g : ℝ → ℝ, IntegrableOn g (Set.Ioi 0) ∧ ∀ x y, 0 < x →
        |x ^ 2 * n x y| ≤ g x ∧ |x ^ 2 * deriv (fun s => n x s) y| ≤ g x ∧
        |Fdens x (n x y)| ≤ g x ∧ |deriv (fun s => Fdens x (n x s)) y| ≤ g x) →
      (∀ y, (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * n x y) = ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * n x 0) ∧
      ∀ y, deriv (fun s => ∫ x in Set.Ioi (0 : ℝ), Fdens x (n x s)) y =
          -(∫ x in Set.Ioi (0 : ℝ),
            (radKompaneetsFlux (fun z => n z y) x) ^ 2 / (x ^ 4 * (n x y * (1 + n x y)))) ∧
        deriv (fun s => ∫ x in Set.Ioi (0 : ℝ), Fdens x (n x s)) y ≤ 0) ∧
    (∀ n : ℝ → ℝ, ContDiffOn ℝ 2 n (Set.Ioi 0) → (∀ x, 0 < x → 0 < n x) →
      ((∀ x, 0 < x → radKompaneetsOp n x = 0) ∧
          Tendsto (fun x => radKompaneetsFlux n x) (𝓝[>] 0) (𝓝 0) ↔
        ∃ μ : ℝ, 0 ≤ μ ∧ ∀ x, 0 < x → n x = 1 / (Real.exp (x + μ) - 1)))

end WantedExt.Physics.RadiativeTransfer
