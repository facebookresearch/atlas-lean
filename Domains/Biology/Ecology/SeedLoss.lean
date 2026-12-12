/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall

/-!
# Seed loss from a habitat patch

The seed loss probability of a habitat patch `H ⊆ ℝ²`, the mean dispersal distance of a
dispersal kernel, and dispersal densities, as in B. Hafner and K. Meyer, "Bounding seed loss from
isolated habitat patches", Bull. Math. Biol. 86 (2024), 141, doi:10.1007/s11538-024-01367-0;
arXiv:2404.09947v1 (2024), Proposition 1.
-/

@[expose] public section

open MeasureTheory
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)

namespace Domains.Biology.Ecology.SeedLoss

/-- **Seed loss probability.** For a set `H ⊆ ℝ²`, a real `A` and a function `f : ℝ² → ℝ`,
`seedLossProb H A f = (1/A) ∫_{x' ∈ H} ∫_{x ∈ Hᶜ} f(x - x') dx dx'`. When `A` is the area of `H`
and `f` is the density of the seed displacement, independent of the parent's position, which is
uniform on `H`, this is the probability that a seed lands outside `H` (Hafner and Meyer (2024),
Proposition 1). As conventions, `1/A = 0` when `A = 0`, so then `seedLossProb H A f = 0`, and
each integral is a Bochner integral, `0` when its integrand is not integrable. -/
noncomputable def seedLossProb (H : Set (Rn 2)) (A : ℝ) (f : Rn 2 → ℝ) : ℝ :=
  (1 / A) * ∫ x' in H, ∫ x in Hᶜ, f (x - x') ∂volume ∂volume

/-- **Mean dispersal distance.** For a function `f : ℝ² → ℝ`, `meanDispersalDist f = ∫ ‖x‖ f(x) dx`.
When `f` is the density of the displacement `X_d` and `E‖X_d‖ < ∞`, this is the expectation
`E‖X_d‖`. The integral is a Bochner integral, `0` when `x ↦ ‖x‖ f(x)` is not integrable. -/
noncomputable def meanDispersalDist (f : Rn 2 → ℝ) : ℝ :=
  ∫ x, ‖x‖ * f x ∂volume

/-- **Dispersal densities.** A dispersal kernel: a nonnegative measurable integrable function
integrating to `1`. -/
def IsDispersalDensity (f : Rn 2 → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Measurable f ∧ Integrable f volume ∧ (∫ x, f x ∂volume) = 1

end Domains.Biology.Ecology.SeedLoss
