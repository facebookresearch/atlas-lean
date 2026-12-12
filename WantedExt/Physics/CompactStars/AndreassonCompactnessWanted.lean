/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Andréasson's sharp `2m/r` bound for static spherically symmetric matter -/

open MeasureTheory Filter Set Topology

namespace WantedExt.Physics.CompactStars

@[expose] public section

/-- Quasi-local mass `m(r) = 4π ∫₀^r s² ρ(s) ds` of a radial energy density `ρ`. -/
noncomputable def starAndreassonMass (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s

/-- Static spherically symmetric Einstein equations in Schwarzschild coordinates
`ds² = -e^{2μ} dt² + e^{2λ} dr² + r² dΩ²` (geometrized units `G = c = 1`), with energy density
`ρ`, radial pressure `p` and tangential pressure `pT`: `ρ, p, pT` are continuous on `[0, ∞)`,
the center is regular (`λ 0 = 0`), for every `r > 0`
`e^{-2λ}(2rλ' - 1) + 1 = 8πr²ρ`, `e^{-2λ}(2rμ' + 1) - 1 = 8πr²p`, the TOV equation
`p' = -μ'(ρ + p) - (2/r)(p - pT)` holds, `2m(r)/r < 1`, and `μ, λ → 0` as `r → ∞`. -/
def starAndreassonEinstein (μ lam ρ p pT : ℝ → ℝ) : Prop :=
  ContinuousOn ρ (Ici 0) ∧ ContinuousOn p (Ici 0) ∧ ContinuousOn pT (Ici 0) ∧
  lam 0 = 0 ∧ ContinuousWithinAt lam (Ici 0) 0 ∧
  (∀ r : ℝ, 0 < r →
    DifferentiableAt ℝ μ r ∧ DifferentiableAt ℝ lam r ∧ DifferentiableAt ℝ p r) ∧
  (∀ r : ℝ, 0 < r →
    Real.exp (-2 * lam r) * (2 * r * deriv lam r - 1) + 1 = 8 * Real.pi * r ^ 2 * ρ r) ∧
  (∀ r : ℝ, 0 < r →
    Real.exp (-2 * lam r) * (2 * r * deriv μ r + 1) - 1 = 8 * Real.pi * r ^ 2 * p r) ∧
  (∀ r : ℝ, 0 < r → deriv p r = -deriv μ r * (ρ r + p r) - 2 / r * (p r - pT r)) ∧
  (∀ r : ℝ, 0 < r → 2 * starAndreassonMass ρ r / r < 1) ∧
  Tendsto μ atTop (𝓝 0) ∧ Tendsto lam atTop (𝓝 0)

/-- Matter hypotheses of Andréasson's theorem with constant `Ω`: for `r ≥ 0`, `ρ ≥ 0`, `p ≥ 0`
and `p + 2 pT ≤ Ω ρ`. -/
def starAndreassonMatter (Ω : ℝ) (ρ p pT : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → 0 ≤ ρ r ∧ 0 ≤ p r ∧ p r + 2 * pT r ≤ Ω * ρ r

/-- Vlasov energy density `ρ = ∫ √(1 + |v|²) g(v) dv` of a momentum distribution `g` of
particles of unit rest mass (orthonormal-frame momenta `v ∈ ℝ³`). -/
noncomputable def starVlasovEnergyDensity (g : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, Real.sqrt (1 + ‖v‖ ^ 2) * g v

/-- Vlasov radial pressure `p = ∫ (e·v)² / √(1 + |v|²) g(v) dv`, with `e` the radial unit
vector. -/
noncomputable def starVlasovRadialPressure (e : EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, (inner ℝ e v) ^ 2 / Real.sqrt (1 + ‖v‖ ^ 2) * g v

/-- Vlasov tangential pressure `pT = ∫ (|v|² - (e·v)²) / (2√(1 + |v|²)) g(v) dv`. -/
noncomputable def starVlasovTangentialPressure (e : EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, (‖v‖ ^ 2 - (inner ℝ e v) ^ 2) / (2 * Real.sqrt (1 + ‖v‖ ^ 2)) * g v

end

/-- **Andréasson's sharp bound on `2m/r`.** Let `(μ, λ, ρ, p, pT)` solve the static spherically
symmetric Einstein equations (`starAndreassonEinstein`) with `ρ ≥ 0`, `p ≥ 0` and
`p + 2pT ≤ Ωρ` for a constant `Ω > 0`. Then for every `r > 0`
`2m(r)/r ≤ ((1 + 2Ω)² - 1)/(1 + 2Ω)²`, and the bound is sharp: for every `ε > 0` some admissible
solution has `2m(r)/r` above the bound minus `ε`. Vlasov moments of a nonnegative momentum
distribution satisfy `p + 2pT ≤ ρ`; hence every static spherically symmetric Einstein–Vlasov
configuration whose matter vanishes outside `r = R` satisfies `2m(r)/r ≤ 8/9` for all `r > 0`,
in particular `2M/R ≤ 8/9` with `M = m(R)`.

Source: H. Andréasson, "Sharp bounds on 2m/r of general spherically symmetric static objects",
J. Differential Equations 245 (2008), 2243–2266, main theorem, abstract and introduction,
<https://doi.org/10.1016/j.jde.2008.05.010>. -/
public theorem_wanted andreasson_compactness_bound :
    (∀ (Ω : ℝ) (μ lam ρ p pT : ℝ → ℝ), 0 < Ω → starAndreassonEinstein μ lam ρ p pT →
      starAndreassonMatter Ω ρ p pT → ∀ r : ℝ, 0 < r →
        2 * starAndreassonMass ρ r / r ≤ ((1 + 2 * Ω) ^ 2 - 1) / (1 + 2 * Ω) ^ 2) ∧
    (∀ Ω : ℝ, 0 < Ω → ∀ ε : ℝ, 0 < ε → ∃ μ lam ρ p pT : ℝ → ℝ,
      starAndreassonEinstein μ lam ρ p pT ∧ starAndreassonMatter Ω ρ p pT ∧
      ∃ r : ℝ, 0 < r ∧
        ((1 + 2 * Ω) ^ 2 - 1) / (1 + 2 * Ω) ^ 2 - ε < 2 * starAndreassonMass ρ r / r) ∧
    (∀ (e : EuclideanSpace ℝ (Fin 3)) (g : EuclideanSpace ℝ (Fin 3) → ℝ), ‖e‖ = 1 →
      (∀ v, 0 ≤ g v) → Integrable (fun v => Real.sqrt (1 + ‖v‖ ^ 2) * g v) →
      0 ≤ starVlasovRadialPressure e g ∧ 0 ≤ starVlasovTangentialPressure e g ∧
      starVlasovRadialPressure e g + 2 * starVlasovTangentialPressure e g ≤
        starVlasovEnergyDensity g) ∧
    (∀ (μ lam ρ p pT : ℝ → ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (e : ℝ → EuclideanSpace ℝ (Fin 3)) (R : ℝ), 0 < R →
      starAndreassonEinstein μ lam ρ p pT →
      (∀ r : ℝ, 0 ≤ r → ‖e r‖ = 1 ∧ (∀ v, 0 ≤ g r v) ∧
        Integrable (fun v => Real.sqrt (1 + ‖v‖ ^ 2) * g r v) ∧
        ρ r = starVlasovEnergyDensity (g r) ∧ p r = starVlasovRadialPressure (e r) (g r) ∧
        pT r = starVlasovTangentialPressure (e r) (g r)) →
      (∀ r : ℝ, R < r → ρ r = 0) →
      (∀ r : ℝ, 0 < r → 2 * starAndreassonMass ρ r / r ≤ 8 / 9) ∧
        2 * starAndreassonMass ρ R / R ≤ 8 / 9)

end WantedExt.Physics.CompactStars
