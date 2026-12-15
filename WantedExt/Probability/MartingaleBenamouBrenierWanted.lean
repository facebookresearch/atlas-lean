/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.MartingaleBenamouBrenier

/-!
# The stretched Brownian motion exists and is unique in law

`MathlibExt.Probability.MartingaleBenamouBrenier` states the martingale Benamou–Brenier problem
and calls an optimizer a stretched Brownian motion. The source shows that, for probability measures
`μ`, `ν` on `ℝᵈ` with finite second moments in convex order, an optimizer exists and is unique in
law. The statement below is that claim, with the law of an optimizer taken as the law of the
process `M = M₀ + ∫ σ dB` on `[0, 1]` in the product `σ`-algebra of `[0, 1] → ℝᵈ`, which is
determined by the finite-dimensional laws, so it does not depend on the version of the Itô
integrals chosen.

The convex order is `IsConvexOrder`, which tests only convex functions integrable for both
measures; the source asks it for every convex real-valued function.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathlibExt.Probability.MartingaleBenamouBrenierWanted

open MathlibExt.Probability.MartingaleBenamouBrenier

/-- **Existence and uniqueness in law of the stretched Brownian motion.** Let `μ` and `ν` be
probability measures on `ℝᵈ` with finite second moments in convex order. Then the martingale
Benamou–Brenier problem has an optimizer (a stretched Brownian motion from `μ` to `ν`, on a
filtered probability space with `Ω : Type`), and any two optimizers, on any two such spaces, have
the same law as processes on `[0, 1]`.

Source: [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale
Benamou–Brenier: a probabilistic perspective* (Theorem 1.5, p. 2, and Theorem 2.2 (3), p. 7;
arXiv version 2)][backhoffveraguas2019martingale], which this statement follows; the proofs
were not read here. The source does not prove that, for measures with finite second moments,
testing only the convex functions integrable for both measures (`IsConvexOrder`) gives its convex
order. -/
public theorem_wanted martingaleBenamouBrenier_exists_unique_in_law {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (hconv : IsConvexOrder μ ν) :
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
        (B : Fin d → ℝ≥0 → Ω → ℝ) (σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
        (M₀ : Ω → EuclideanSpace ℝ (Fin d)),
      IsStretchedBrownianMotion.{0} μ ν P F B σ M₀) ∧
    ∀ (Ω Ω' : Type) (mΩ : MeasurableSpace Ω) (mΩ' : MeasurableSpace Ω')
      (P : Measure Ω) (P' : Measure Ω') (F : Filtration ℝ≥0 mΩ) (F' : Filtration ℝ≥0 mΩ')
      (B : Fin d → ℝ≥0 → Ω → ℝ) (B' : Fin d → ℝ≥0 → Ω' → ℝ)
      (σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (σ' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ)
      (M₀ : Ω → EuclideanSpace ℝ (Fin d)) (M₀' : Ω' → EuclideanSpace ℝ (Fin d)),
      IsStretchedBrownianMotion.{0} μ ν P F B σ M₀ →
      IsStretchedBrownianMotion.{0} μ ν P' F' B' σ' M₀' →
        P.map (fun ω (t : Set.Icc (0 : ℝ≥0) 1) ↦ mbbProcess P F B σ M₀ t ω) =
          P'.map (fun ω (t : Set.Icc (0 : ℝ≥0) 1) ↦ mbbProcess P' F' B' σ' M₀' t ω)

end MathlibExt.Probability.MartingaleBenamouBrenierWanted
