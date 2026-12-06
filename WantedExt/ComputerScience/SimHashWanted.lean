/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing
public import MathlibExt.Probability.Distributions.StdGaussianHyperplane
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Charikar's SimHash collision law

Wanted collision probabilities and locality sensitivity for Gaussian hyperplane hashing.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LocalitySensitiveHashing

open MeasureTheory ProbabilityTheory InnerProductGeometry

/-- The bit assigned by the hyperplane with normal vector `r`, with zero on the nonnegative side. -/
noncomputable def simHash {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r u : E) : Bool := by
  classical
  exact decide (0 ≤ inner ℝ u r)

/-- The SimHash collision formula and its angular and cosine locality-sensitivity refinements
for a seed law `μ`. Cosine similarity is represented by the distance `1 - inner ℝ u v`. -/
def HasSimHashCollisionLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] : Prop :=
  (∀ (u v : E), u ≠ 0 → v ≠ 0 →
    (μ {r | simHash r u = simHash r v}).toReal = 1 - angle u v / Real.pi) ∧
  (∀ (u v : E), ‖u‖ = 1 → ‖v‖ = 1 →
    (μ {r | simHash r u = simHash r v}).toReal =
      1 - Real.arccos (inner ℝ u v) / Real.pi) ∧
  (∀ (θ₁ θ₂ : ℝ), θ₁ < θ₂ →
    IsLocalitySensitive (X := {u : E // u ≠ 0})
      (fun u v => angle u.val v.val) μ (fun r u => simHash r u.val)
      θ₁ θ₂ (1 - θ₁ / Real.pi) (1 - θ₂ / Real.pi)) ∧
  (∀ (s₁ s₂ : ℝ), s₂ < s₁ →
    IsLocalitySensitive (X := {u : E // ‖u‖ = 1})
      (fun u v => 1 - inner ℝ u.val v.val) μ (fun r u => simHash r u.val)
      (1 - s₁) (1 - s₂)
      (1 - Real.arccos s₁ / Real.pi) (1 - Real.arccos s₂ / Real.pi))

/-- **Charikar's SimHash collision law.** In a finite-dimensional real inner-product space,
choose a standard Gaussian hyperplane normal. For nonzero vectors the nonnegative sign bits
agree with probability `1 - angle u v / π`; for unit vectors this is
`1 - arccos (inner ℝ u v) / π`. On nonzero vectors the hash is
`(θ₁, θ₂, 1 - θ₁ / π, 1 - θ₂ / π)`-sensitive for angular distance whenever `θ₁ < θ₂`.
On unit vectors, similarity at least `s₁` gives collision probability at least
`1 - arccos s₁ / π`, and similarity at most `s₂` gives probability at most
`1 - arccos s₂ / π`, whenever `s₂ < s₁`. Both cutoffs are inclusive, and collision events
are measurable. All four conclusions also hold for independent standard-normal coordinates
in Euclidean space, including dimension zero.

The Borel measurable structure supplies the standard Gaussian law. The collision formula
follows from `MathlibExt.Probability.Distributions.StdGaussianHyperplane.stdGaussian_sign_ne`
after normalizing nonzero vectors and taking the complement of sign disagreement.

Source: M. S. Charikar, *Similarity Estimation Techniques from Rounding Algorithms*,
Proceedings of the 34th ACM Symposium on Theory of Computing, 2002. -/
theorem_wanted simHash_collision (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    HasSimHashCollisionLaw E (stdGaussian E) ∧
      ∀ n : ℕ, HasSimHashCollisionLaw (EuclideanSpace ℝ (Fin n))
        ((Measure.pi fun _ : Fin n => gaussianReal 0 1).map (WithLp.toLp 2))

end Cslib.Algorithms.Lean.LocalitySensitiveHashing
