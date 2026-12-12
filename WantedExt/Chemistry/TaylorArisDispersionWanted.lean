/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.FluidDynamics.LaminarFlowPorts
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Taylor–Aris dispersion in a circular tube -/

open Set

namespace WantedExt.Chemistry

/-- In steady, fully developed Poiseuille flow through a straight circular tube of radius
`R > 0`, a passive, nonreacting solute with constant isotropic molecular diffusivity `D > 0`
and an impermeable wall has long-time effective axial diffusivity
`D + U ^ 2 * R ^ 2 / (48 * D)`, where `U` is the signed cross-sectional mean velocity.
The hypothesis `hU` identifies this mean with the existing pipe flow; it can be instantiated
using `FlowCoordinateBernoulli.pipeMeanVelocity_eq` with `U = G * R ^ 2 / (8 * μ)`.

The radial correction is twice continuously differentiable on `[0, R]`, regular at the axis,
with zero normal derivative at the wall and zero weighted mean. Derivatives at the endpoints
are taken within `[0, R]`. Its averaged flux defines the effective coefficient independently
of the claimed formula. The statement includes existence of a correction, its gradient, the
flux/energy identity and polynomial mean giving the factor `1/48`. The enhancement is
nonnegative, positive for nonzero `U`, zero at `U = 0`, and invariant under flow reversal.

This coefficient belongs to the long-time, cross-sectionally averaged Taylor–Aris model,
after transverse diffusion has sampled the section, at times long compared with `R ^ 2 / D`
and away from tube-end effects. It does not assert an exact one-dimensional concentration
profile at every time.

Sources: R. Aris, *On the dispersion of a solute in a fluid flowing through a tube*,
Proceedings of the Royal Society A 235 (1956), 67–77,
https://doi.org/10.1098/rspa.1956.0065; H. S. Fogler, *Elements of Chemical Reaction
Engineering*, 5th ed., §18.4.4, Eq. (18-33). -/
public theorem_wanted taylorAris_dispersion {μ R D : ℝ} (G U z : ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hD : 0 < D)
    (hU : FlowCoordinateBernoulli.pipeMeanVelocity G μ R z = U) :
    let mean : (ℝ → ℝ) → ℝ := fun f => (2 / R ^ 2) * ∫ r in (0 : ℝ)..R, r * f r
    let u : ℝ → ℝ := fun r => FlowCoordinateBernoulli.pipePoiseuilleVelocity G μ R
      (FlowCoordinateBernoulli.crossSectionPoint z (r, 0)) 2
    let radialDeriv : (ℝ → ℝ) → ℝ → ℝ := fun χ => derivWithin χ (Icc 0 R)
    let IsCorrector : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun V v χ =>
      ContDiffOn ℝ 2 χ (Icc 0 R) ∧
        (∀ r ∈ Ioo 0 R,
          -D * deriv (fun s => s * radialDeriv χ s) r = r * (v r - V)) ∧
        radialDeriv χ 0 = 0 ∧ radialDeriv χ R = 0 ∧ mean χ = 0
    let effective : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun V v χ =>
      D + mean (fun r => (v r - V) * χ r)
    (∀ r ∈ Icc 0 R, u r = 2 * U * (1 - r ^ 2 / R ^ 2)) ∧
      (∃ χ, IsCorrector U u χ) ∧
      mean (fun r => r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2) = R ^ 2 / 12 ∧
      ∀ χ, IsCorrector U u χ →
        (∀ r ∈ Icc 0 R,
          radialDeriv χ r = -(U * r) / (2 * D) * (1 - r ^ 2 / R ^ 2)) ∧
        effective U u χ - D = D * mean (fun r => radialDeriv χ r ^ 2) ∧
        effective U u χ = D + U ^ 2 * R ^ 2 / (48 * D) ∧
        D ≤ effective U u χ ∧
        (U ≠ 0 → D < effective U u χ) ∧
        (U = 0 → effective U u χ = D) ∧
        IsCorrector (-U) (fun r => -u r) (fun r => -χ r) ∧
        effective (-U) (fun r => -u r) (fun r => -χ r) = effective U u χ

end WantedExt.Chemistry
