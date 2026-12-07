/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Perimeter-to-area bounds on seed loss from a habitat patch

A plant population is spread uniformly over a habitat patch `H ⊆ ℝ²`, an open set of finite
area `A` and perimeter `L`. Each seed is displaced from its parent at `x'` by a random vector
`X_d` with density `f_d`, independent of `x'`, with mean dispersal distance `μ = E|X_d| < ∞`.
The seed loss probability `p` is the chance that a random seed lands outside `H`, in
double-integral form `p = (1/A) ∫∫_{x' ∈ H} ∫∫_{x ∈ Hᶜ} f_d(x - x') dA dA` (Hafner and
Meyer (2024), Proposition 1). Hafner and Meyer (2024) showed `p ≤ μL/(2A)`, and
`p ≤ μL/(πA)` when the dispersal kernel is rotationally symmetric, `f_d(r, θ) = f̂_d(r)`.

Recorded here: both bounds as a single statement (Theorem 7 of the source). The openness of
`H` is the source's hypothesis. Perimeter is rendered as the 1-dimensional Hausdorff measure
of the topological boundary of `H`; the density, measurability and finite-mean hypotheses are
the standard rendering of the source's setting.

Sources: B. Hafner and K. Meyer, "Bounding seed loss from isolated habitat patches", Bull.
Math. Biol. 86 (2024), 141, doi:10.1007/s11538-024-01367-0; arXiv:2404.09947 (2024),
Theorem 7 (Proposition 1, Lemma 2, Proposition 4, Lemmas 5–6).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Biology.SeedLossWanted

/-- **The plane.** The habitat patch lives in `ℝ²`, as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- **Seed loss probability.** For a set `H ⊆ ℝ²`, a real `A` and a function `f : ℝ² → ℝ`,
`seedLossProb H A f = (1/A) ∫_{x' ∈ H} ∫_{x ∈ Hᶜ} f(x - x') dx dx'`. When `A` is the area of `H`
and `f` is the density of the seed displacement, independent of the parent's position, which is
uniform on `H`, this is the probability that a seed lands outside `H` (Hafner and Meyer (2024),
Proposition 1). -/
noncomputable def seedLossProb (H : Set Plane) (A : ℝ) (f : Plane → ℝ) : ℝ :=
  (1 / A) * ∫ x' in H, ∫ x in Hᶜ, f (x - x') ∂volume ∂volume

/-- **Mean dispersal distance.** For a function `f : ℝ² → ℝ`, `meanDispersalDist f = ∫ ‖x‖ f(x) dx`.
When `f` is the density of the displacement `X_d`, this is the expectation `E‖X_d‖`. -/
noncomputable def meanDispersalDist (f : Plane → ℝ) : ℝ :=
  ∫ x, ‖x‖ * f x ∂volume

/-- **Dispersal densities.** A dispersal kernel: a nonnegative measurable integrable function
integrating to `1`. -/
def IsDispersalDensity (f : Plane → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Measurable f ∧ Integrable f volume ∧ (∫ x, f x ∂volume) = 1

/-- **Perimeter-to-area bounds on seed loss.** Let `H ⊆ ℝ²` be open, of finite area
`A = volume(H) > 0` and finite perimeter `L`, the 1-dimensional Hausdorff measure of its
boundary. Let `f_d` be a dispersal density with mean dispersal distance `μ = E|X_d| < ∞`. Then
the seed loss probability satisfies `p ≤ μL/(2A)`, and if `f_d` is radial (`f_d(x) = f_d(y)`
whenever `‖x‖ = ‖y‖`), `p ≤ μL/(πA)`.

Source: Hafner and Meyer (2024), Theorem 7; preprint arXiv:2404.09947. -/
public theorem_wanted seedLossProb_le
    (H : Set Plane) (hHopen : IsOpen H)
    (A : ℝ) (hA : (volume H).toReal = A) (hAfin : volume H < ∞) (hApos : 0 < A)
    (L : ℝ) (hL : (μH[(1 : ℝ)] (frontier H)).toReal = L)
    (hLfin : μH[(1 : ℝ)] (frontier H) < ∞)
    (f : Plane → ℝ) (hf : IsDispersalDensity f)
    (μ : ℝ) (hμ : meanDispersalDist f = μ)
    (hμfin : Integrable (fun x => ‖x‖ * f x) volume) :
    seedLossProb H A f ≤ μ * L / (2 * A) ∧
      (MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted.IsRadial (n := 2) f →
        seedLossProb H A f ≤ μ * L / (Real.pi * A))

end WantedExt.Biology.SeedLossWanted
