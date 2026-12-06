/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Energy fluctuations of black-body radiation -/

open Filter Topology

namespace WantedExt.Chemistry

/-- The last argument varies temperature at fixed frequency and constants. -/
public noncomputable def planckSpectralEnergyDensity (h c k ν T : ℝ) : ℝ :=
  (8 * Real.pi * h * ν ^ 3 / c ^ 3) / (Real.exp (h * ν / (k * T)) - 1)

/-- Einstein's black-body energy fluctuation formula, the Wien and Rayleigh–Jeans identities,
and its finite-band and narrow-band continuum interpretations. The constants `h`, `c`, `k`,
frequency and temperature are positive; differentiation varies temperature only.

The independent canonical continuum model is specified at the level of its first two cumulants.
A photon mode has energy quantum `ε f = h * f` and canonical mean occupation
`occupation f T = 1 / (exp (h * f / (k * T)) - 1)`. Its mean energy and energy variance are
`modeMean f T` and `modeVariance f T`, respectively. The hypotheses `hcanonicalMean` and
`hindependentVariance` replace sums of these mode moments by integrals against the continuum
mode density `g`, including both polarizations. Variance additivity is the assumed moment-level
consequence of mode independence. This moment model does not specify a microscopic probability
space or the discrete spectrum of a finite cavity.
The hypotheses apply to every positive finite band, so they also
apply to the shrinking bands in the two right-hand limits. Multiplying the left-endpoint
integrand by a positive bandwidth is an approximation, not an exact finite-band formula.

Sources: A. Einstein, *Zum gegenwärtigen Stande des Strahlungsproblems*, Physikalische
Zeitschrift 10 (1909), 185–193; English translation DOI: 10.1515/9780691272184-010.
S. Varró, *Einstein's fluctuation formula. A historical overview*, Fluctuation and Noise
Letters 6 (2006), R11–R46, DOI: 10.1142/S0219477506003379, arXiv:quant-ph/0611023v1,
Eqs. (3), (5), (10)–(14) and the differential mode count after (14).
F. E. Irons, *Reappraising Einstein's 1909 application of fluctuation theory to Planckian
radiation*, American Journal of Physics 72 (2004), 1059–1067, DOI: 10.1119/1.1767098.
The finite-band integrals and right-hand limits are the continuum refinements of the spectral
formula. -/
public theorem_wanted blackBody_energy_fluctuations (h c k : ℝ)
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) :
    let ρ : ℝ → ℝ → ℝ := planckSpectralEnergyDensity h c k
    let ρW : ℝ → ℝ → ℝ := fun ν T =>
      (8 * Real.pi * h * ν ^ 3 / c ^ 3) * Real.exp (-(h * ν / (k * T)))
    let ρRJ : ℝ → ℝ → ℝ := fun ν T => 8 * Real.pi * ν ^ 2 * k * T / c ^ 3
    let g : ℝ → ℝ := fun f => 8 * Real.pi * f ^ 2 / c ^ 3
    let ε : ℝ → ℝ := fun f => h * f
    let occupation : ℝ → ℝ → ℝ := fun f T => 1 / (Real.exp (h * f / (k * T)) - 1)
    let modeMean : ℝ → ℝ → ℝ := fun f T => ε f * occupation f T
    let modeVariance : ℝ → ℝ → ℝ := fun f T =>
      ε f ^ 2 * occupation f T * (1 + occupation f T)
    let fluctuation : ℝ → ℝ → ℝ := fun f T =>
      h * f * ρ f T + c ^ 3 / (8 * Real.pi * f ^ 2) * (ρ f T) ^ 2
    (∀ (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T),
      (DifferentiableAt ℝ (ρ ν) T ∧
        k * T ^ 2 * deriv (ρ ν) T = fluctuation ν T) ∧
      (DifferentiableAt ℝ (ρW ν) T ∧
        k * T ^ 2 * deriv (ρW ν) T = h * ν * ρW ν T) ∧
      (DifferentiableAt ℝ (ρRJ ν) T ∧
        k * T ^ 2 * deriv (ρRJ ν) T =
          c ^ 3 / (8 * Real.pi * ν ^ 2) * (ρRJ ν T) ^ 2)) ∧
    ∀ (T V : ℝ) (hT : 0 < T) (hV : 0 < V)
      (bandMean bandVariance : ℝ → ℝ → ℝ)
      (hcanonicalMean : ∀ (a b : ℝ) (ha : 0 < a) (hab : a < b),
        bandMean a b = V * ∫ f in a..b, g f * modeMean f T)
      (hindependentVariance : ∀ (a b : ℝ) (ha : 0 < a) (hab : a < b),
        bandVariance a b = V * ∫ f in a..b, g f * modeVariance f T),
      (∀ (a b : ℝ) (ha : 0 < a) (hab : a < b),
        bandMean a b = V * ∫ f in a..b, ρ f T ∧
        bandVariance a b = V * ∫ f in a..b, fluctuation f T) ∧
      ∀ (ν : ℝ) (hν : 0 < ν),
        Tendsto (fun δ : ℝ => bandMean ν (ν + δ) / (V * δ))
          (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (ρ ν T)) ∧
        Tendsto (fun δ : ℝ => bandVariance ν (ν + δ) / (V * δ))
          (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (fluctuation ν T))

end WantedExt.Chemistry
