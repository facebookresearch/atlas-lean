/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Hopf–Bronstein surface temperature of the Milne problem -/

open Filter Topology MeasureTheory

namespace WantedExt.Physics.RadiativeTransfer

open WantedExt.Physics.AstrophysicalFluids

/-- **Hopf–Bronstein boundary value of the Milne problem.** For a semi-infinite gray atmosphere
in radiative equilibrium, the source function solves the Milne equation
`S(τ) = ½ ∫₀^∞ E₁(|t - τ|) S(t) dt` (`radExpIntegralE1`).

* Up to a positive constant factor there is exactly one continuous nonnegative solution on
  `[0, ∞)`, not identically zero, of at most linear growth.
* Normalize it so that `S(τ)/τ → 1` and define the Hopf function `q(τ) = S(τ) - τ`, so that
  `T⁴(τ) = ¾ T_eff⁴ (τ + q(τ))`. Then `q` is continuous and monotone increasing on `[0, ∞)`,
  `q(0) = 1/√3` and `q(τ) → q(∞)` with `0.7103 < q(∞) < 0.7105`.
* Consequently `T(0)⁴ = ¾ T_eff⁴ q(0) = (√3/4) T_eff⁴`, i.e. `T(0) = (√3/4)^(1/4) T_eff`.

Sources: E. Hopf, "Remarks on the Schwarzschild–Milne model of the outer layers of a star",
Monthly Notices of the Royal Astronomical Society 90 (1930), 287–293,
doi:10.1093/mnras/90.3.287; M. Bronstein, Zeitschrift für Physik 58 (1929), 696 and 59 (1929),
144; E. Hopf, *Mathematical Problems of Radiative Equilibrium*, Cambridge Tracts in Mathematics
and Mathematical Physics 31, Cambridge University Press (1934); S. Chandrasekhar, *Radiative
Transfer*, Clarendon Press (1950). -/
public theorem_wanted hopf_bronstein_milne_surface_temperature :
    let IsMilne : (ℝ → ℝ) → Prop := fun S =>
      ContinuousOn S (Set.Ici 0) ∧ (∀ τ, 0 ≤ τ → 0 ≤ S τ) ∧ (∃ τ, 0 ≤ τ ∧ S τ ≠ 0) ∧
      (∃ C : ℝ, ∀ τ, 0 ≤ τ → S τ ≤ C * (1 + τ)) ∧
      ∀ τ, 0 ≤ τ → S τ = (1 / 2) * ∫ t in Set.Ioi (0 : ℝ), radExpIntegralE1 |t - τ| * S t
    -- existence and uniqueness up to a constant factor
    (∃ S, IsMilne S) ∧
    (∀ S S', IsMilne S → IsMilne S' → ∃ c : ℝ, 0 < c ∧ ∀ τ, 0 ≤ τ → S' τ = c * S τ) ∧
    -- the normalized solution and its Hopf function
    ∃ S, IsMilne S ∧ Tendsto (fun τ => S τ / τ) atTop (𝓝 1) ∧
      let q : ℝ → ℝ := fun τ => S τ - τ
      ContinuousOn q (Set.Ici 0) ∧ MonotoneOn q (Set.Ici 0) ∧
      q 0 = 1 / Real.sqrt 3 ∧
      (∃ qinf : ℝ, Tendsto q atTop (𝓝 qinf) ∧ 0.7103 < qinf ∧ qinf < 0.7105) ∧
      ∀ Teff : ℝ, 0 < Teff →
        (3 / 4) * Teff ^ 4 * q 0 = Real.sqrt 3 / 4 * Teff ^ 4 ∧
        ((3 / 4) * Teff ^ 4 * q 0) ^ (1 / 4 : ℝ) = (Real.sqrt 3 / 4) ^ (1 / 4 : ℝ) * Teff

end WantedExt.Physics.RadiativeTransfer
