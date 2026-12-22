/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Admixture.AdmixtureExperiment
public import Domains.Biology.PopulationGenetics.Admixture.TwoPopulationAnchors
public import Domains.Biology.PopulationGenetics.Admixture.MarkerRigidity

/-! # Nonvacuous consistency of diploid admixture fits

The finite-prefix weighted-distance conclusion of Theorem 1 is handled by
`prefix_near_zero`. It gives no error control on the fitted rectangle. The
probabilistic target below instead controls the observable probabilities on
that same rectangle, not the factors or a chosen labeling.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Theorem 1 and Corollaries 5.2 and 5.10.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace WantedExt.Biology.AdmixtureMLEWanted

open Domains.Biology.PopulationGenetics.AdmixtureMLE

/-- For fixed ancestral dimension, the average absolute error of the fitted
success probabilities on the actual observation rectangle tends to zero in
probability, along independent growth of the two dimensions. This is not a
factor-consistency theorem.

Derived here as a stronger, nonvacuous observable target. A proof route uses a
fixed-resolution coordinate net of size exponential in `K*(n+m)` and positive
upper envelopes for the genotype likelihood factors. The square-root
likelihood-ratio bound on each envelope for a separated candidate decays
exponentially in `n*m`. This avoids log singularities at zero.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Theorem 1 and its proof. -/
theorem_wanted rectangle_success_consistent {Ω K : Type*} [MeasurableSpace Ω] [Fintype K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (truth : Factors ℕ ℕ K) (htruth : Valid truth)
    (e : Experiment Ω K μ truth) (mle : RectangleMLE e) (eps : ℝ) (heps : 0 < eps) :
    RectLimit (fun n m => μ.real {ω |
      eps ≤ rectangleError (mle.fit n m ω) (restrictRectangle truth n m)}) 0

/-- Single-individual ancestry consistency at known frequencies under the
paper's positive limiting average KL condition for every other ancestry.
Only row zero of the independent array is sampled. Label switching is not an
ambiguity in this setup because the frequency rows are fixed with their labels.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Corollary 5.10 and condition (AU). -/
theorem_wanted known_frequency_consistent {Ω K : Type*} [MeasurableSpace Ω] [Fintype K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (truth : Factors ℕ ℕ K) (htruth : Valid truth)
    (e : Experiment Ω K μ truth) (hAU : AverageUnique truth.P (truth.Q 0))
    (est : ℕ → Ω → K → ℝ) (hm : ∀ m k, Measurable (fun ω => est m ω k))
    (hopt : ∀ m ω, OnSimplex (est m ω) ∧ ∀ q, OnSimplex q →
      (∏ j ∈ Finset.range m, genotypeMass (∑ k, q k * truth.P k j) (e.observe (0,j) ω)) ≤
        ∏ j ∈ Finset.range m, genotypeMass (∑ k, est m ω k * truth.P k j) (e.observe (0,j) ω))
    (eps : ℝ) (heps : 0 < eps) :
    Tendsto (fun m => μ.real {ω | eps ≤ ∑ k, |est m ω k - truth.Q 0 k|}) atTop (𝓝 0)

end WantedExt.Biology.AdmixtureMLEWanted
