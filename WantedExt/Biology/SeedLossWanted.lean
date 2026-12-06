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
double-integral form `p = (1/A) ∫∫_{x' ∈ H} ∫∫_{x ∈ Hᶜ} f_d(x - x') dA dA` (Proposition 1 of
the source). Hafner and Meyer (2024) showed `p ≤ μL/(2A)`, and `p ≤ μL/(πA)` when the
dispersal kernel is rotationally symmetric, `f_d(r, θ) = f̂_d(r)`.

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

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Biology.SeedLossWanted

/-- **The plane.** The habitat patch lives in `ℝ²`, as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- **Seed loss probability.** The chance that a random seed lands outside `H`, in the
double-integral form of Proposition 1 of the source:
`p = (1/A) ∫∫_{x' ∈ H} ∫∫_{x ∈ Hᶜ} f_d(x - x') dA dA`. -/
noncomputable def seedLossProb (H : Set Plane) (A : ℝ) (f : Plane → ℝ) : ℝ :=
  (1 / A) * ∫ x' in H, ∫ x in Hᶜ, f (x - x') ∂volume ∂volume

/-- **Mean dispersal distance.** `μ = E|X_d| = ∫ |x| f_d(x) dA`. -/
noncomputable def meanDispersalDist (f : Plane → ℝ) : ℝ :=
  ∫ x, ‖x‖ * f x ∂volume

/-- **Dispersal densities.** A dispersal kernel: a nonnegative measurable integrable function
integrating to `1`. -/
def IsDispersalDensity (f : Plane → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Measurable f ∧ Integrable f volume ∧ (∫ x, f x ∂volume) = 1

/-- **Rotational symmetry.** The kernel depends only on the distance from the origin:
`f_d(x) = f̂_d(|x|)` for some radial profile `f̂_d`. -/
def IsRadial (f : Plane → ℝ) : Prop :=
  ∃ fhat : ℝ → ℝ, ∀ x, f x = fhat ‖x‖

/-- **Perimeter-to-area bounds on seed loss.** Let `H ⊆ ℝ²` be open, of finite area
`A = volume(H) > 0` and perimeter `L`, the 1-dimensional Hausdorff measure of its boundary.
Let `f_d` be a dispersal density with mean dispersal distance `μ = E|X_d| < ∞`. Then the seed
loss probability satisfies `p ≤ μL/(2A)`, and if `f_d` is rotationally symmetric,
`p ≤ μL/(πA)`.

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
      (IsRadial f → seedLossProb H A f ≤ μ * L / (Real.pi * A))

end WantedExt.Biology.SeedLossWanted
