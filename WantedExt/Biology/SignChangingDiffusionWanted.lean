/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.FisherKPPClassification
public import MathlibExt.Dynamics.PoincareBendixson
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace WantedExt.Biology.SignChangingDiffusionWanted

open Filter Topology
open scoped ContDiff

/-- Diffusivity of isolated (`Di`) and grouped (`Dg`) agents:
`D(s) = Di * (1 - 4 * s + 3 * s ^ 2) + Dg * (4 * s - 3 * s ^ 2)`. -/
def diffusivity (Di Dg s : ℝ) : ℝ :=
  Di * (1 - 4 * s + 3 * s ^ 2) + Dg * (4 * s - 3 * s ^ 2)

/-- Logistic reaction with proliferation rate `lambda`. -/
def reaction (lambda s : ℝ) : ℝ := lambda * s * (1 - s)

/-- A classical, non-shock-fronted profile for `U(x,t) = u(x - c*t)` solving
`U_t = (D(U) U_x)_x + R(U)`. Here smoothness means `C¹` regularity with a pointwise
differentiable flux. The flux equation also holds at zeros of `D`. -/
def IsSmoothWaveProfile (Di Dg lambda c : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧
    ∀ z : ℝ, HasDerivAt (fun y => diffusivity Di Dg (u y) * deriv u y)
      (-c * deriv u z - reaction lambda (u z)) z

/-- **Smooth monotone travelling waves with sign-changing diffusivity.**
For `lambda > 0` and `Di > 4*Dg > 0`, every speed `c ≥ 2*sqrt(lambda*Di)` admits a smooth,
nonincreasing, nonnegative profile tending to `1` at negative infinity and `0` at positive
infinity. The wave `U(x,t) = u(x - c*t)` solves
`U_t = (D(U) U_x)_x + lambda*U*(1-U)`, with `D = diffusivity Di Dg`.
Here "smooth" means a classical, non-shock-fronted wave: the profile is `C¹` and its flux
has the specified derivative at every real point, including where the diffusivity vanishes.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson,
"Travelling wave solutions in a negative nonlinear diffusion-reaction model",
Journal of Mathematical Biology 81 (2020), 1495–1522, Theorem 1,
https://doi.org/10.1007/s00285-020-01547-1. -/
public theorem_wanted exists_smooth_monotone_wave
    (Di Dg lambda c : ℝ) (hlambda : 0 < lambda) (hDg : 0 < Dg) (hDi : 4 * Dg < Di)
    (hc : 2 * Real.sqrt (lambda * Di) ≤ c) :
    ∃ u : ℝ → ℝ, IsSmoothWaveProfile Di Dg lambda c u ∧ Antitone u ∧
      (∀ z : ℝ, 0 ≤ u z) ∧ Tendsto u atBot (𝓝 1) ∧ Tendsto u atTop (𝓝 0)

end WantedExt.Biology.SignChangingDiffusionWanted
