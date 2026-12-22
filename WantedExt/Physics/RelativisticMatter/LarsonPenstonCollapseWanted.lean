/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import Mathlib.Analysis.Analytic.Basic

/-! # Guo–Hadžić–Jang: the Larson–Penston self-similar collapse

Radially symmetric isothermal Euler–Poisson flow (`G = 1`, `p = ρ`): density `ρ(t, r)`, radial
velocity `u(t, r)` (velocity field `u x/r`), enclosed mass `m(t, r) = 4π ∫_0^r ρ(t, s) s² ds`,
so that the Poisson equation `ΔΦ = 4πρ` gives `∇Φ = m x / r³`. The system is
`∂_t ρ + r⁻² ∂_r (r² ρ u) = 0` and `ρ (∂_t u + u ∂_r u) + ∂_r ρ + ρ m / r² = 0`.
-/

@[expose] public section

open Set Filter Topology Real
open WantedExt.Physics.BlackHoles
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.RelativisticMatter

/-- The enclosed mass `m(r) = 4π ∫_0^r ρ(s) s² ds` of a radial density `ρ`. -/
def rmEnclosedMass (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * π * ∫ s in (0 : ℝ)..r, ρ s * s ^ 2

/-- The residuals of the radially symmetric isothermal Euler–Poisson system at `(t, r)`:
the continuity residual `∂_t ρ + r⁻² ∂_r(r² ρ u)` and the momentum residual
`ρ (∂_t u + u ∂_r u) + ∂_r ρ + ρ m / r²`, with `m = rmEnclosedMass (ρ t)`. -/
def rmEulerPoissonResidual (ρ u : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ × ℝ :=
  (deriv (fun s => ρ s r) t + (r ^ 2)⁻¹ * deriv (fun q => q ^ 2 * ρ t q * u t q) r,
   ρ t r * (deriv (fun s => u s r) t + u t r * deriv (u t) r) + deriv (ρ t) r +
     ρ t r * rmEnclosedMass (ρ t) r / r ^ 2)

/-- **Guo–Hadžić–Jang theorem (2021).** There is a self-similar profile `(ρ̃, ũ)`, real-analytic
on `[0, ∞)`, with `ρ̃ > 0` and `ũ(0) = 0` (regular centre), meeting the sonic line
`(ũ(y) + y)² = 1` at exactly one point `y_* > 0` (and analytic across it), such that `y² ρ̃(y)`
and `ũ(y)` converge to finite non-zero limits as `y → ∞`, and such that
`ρ(t, r) = ρ̃(r/(-t)) / (-t)²`, `u(t, r) = ũ(r/(-t))` is a smooth radially symmetric solution of
the isothermal Euler–Poisson system for `t < 0`. Its central density `ρ(t, 0) = ρ̃(0)(-t)^{-2}`
blows up as `t → 0⁻`, while at each fixed `r > 0` the density converges to `L r^{-2}` with
`L = lim y² ρ̃(y) ≠ 0`: the Larson–Penston collapse.

Sources: Y. Guo, M. Hadžić and J. Jang, Larson–Penston self-similar gravitational collapse,
Comm. Math. Phys. 386 (2021), 1551–1601; Y. Guo, M. Hadžić, J. Jang and M. Schrecker,
Gravitational collapse for polytropic gaseous stars: self-similar solutions, Arch. Ration.
Mech. Anal. 246 (2022), 957–1066. -/
public theorem_wanted guo_hadzic_jang_larson_penston_collapse :
    ∃ ρt ut : ℝ → ℝ, AnalyticOnNhd ℝ ρt (Ici 0) ∧ AnalyticOnNhd ℝ ut (Ici 0) ∧
      (∀ y ≥ 0, 0 < ρt y) ∧ ut 0 = 0 ∧
      (∃! ys : ℝ, 0 < ys ∧ (ut ys + ys) ^ 2 = 1) ∧
      (∃ L, L ≠ 0 ∧ Tendsto (fun y => y ^ 2 * ρt y) atTop (𝓝 L)) ∧
      (∃ U, U ≠ 0 ∧ Tendsto ut atTop (𝓝 U)) ∧
      let ρ : ℝ → ℝ → ℝ := fun t r => ρt (r / (-t)) / (-t) ^ 2
      let u : ℝ → ℝ → ℝ := fun t r => ut (r / (-t))
      (∀ t < 0, ∀ r > 0, rmEulerPoissonResidual ρ u t r = (0, 0)) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) => ρ p.1 (bhEuclidRadius p.2)) (Iio 0 ×ˢ univ) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) =>
        u p.1 (bhEuclidRadius p.2) * p.2 i / bhEuclidRadius p.2) (Iio 0 ×ˢ univ)) ∧
      Tendsto (fun t => ρ t 0) (𝓝[<] 0) atTop ∧
      ∃ L, L ≠ 0 ∧ ∀ r > 0, Tendsto (fun t => ρ t r) (𝓝[<] 0) (𝓝 (L / r ^ 2))

end WantedExt.Physics.RelativisticMatter
