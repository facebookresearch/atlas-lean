/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GeneralizationBounds.AverageReplaceOne

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- **Expected generalization gap as a replace-one difference.** For a positive sample size
`m`, let `S` be an i.i.d. sample from the example probability law `ν`, `z'` a fresh example,
`i` a uniform sample coordinate and `r` a seed from the probability law `ρ`, all independent.
The expected true risk minus empirical risk of `A S r` equals the expected loss of the
replaced-sample learner minus that of the original-sample learner, both evaluated at `S i`.
Both learner runs use the same seed `r`.

Use the same independent random seed for both runs of the learner, and assume that each of
the two losses on the right is integrable under the joint law of the sample, fresh example,
index and seed. These are the two integrability assumptions of `IsOnAverageReplaceOneStable`;
they give integrable risk fibres for almost every sample-and-seed pair, and exceptional null
fibres do not affect the outer expectation.

Source: Shalev-Shwartz and Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, §13.2, Theorem 13.2, Eq. (13.6), with an explicit independent seed for randomized
learners. https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf -/
public theorem_wanted expected_generalization_gap_eq_replace_one {𝒵 H R : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace R] {m : ℕ} [NeZero m]
    (L : H → 𝒵 → ℝ) (A : (Fin m → 𝒵) → R → H)
    (ρ : Measure R) [IsProbabilityMeasure ρ] (ν : Measure 𝒵) [IsProbabilityMeasure ν] :
    let μ := (Measure.pi fun _ : Fin m => ν).prod
      (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))
    let replaced : (Fin m → 𝒵) × 𝒵 × Fin m × R → ℝ := fun (S, z', i, r) =>
      L (A (Function.update S i z') r) (S i)
    let original : (Fin m → 𝒵) × 𝒵 × Fin m × R → ℝ := fun (S, _, i, r) =>
      L (A S r) (S i)
    Integrable replaced μ → Integrable original μ →
      (∫ x, (risk L ν (A x.1 x.2) - empiricalRisk L x.1 (A x.1 x.2))
        ∂((Measure.pi fun _ : Fin m => ν).prod ρ)) =
        ∫ x, (replaced x - original x) ∂μ

end CSLibExt.MachineLearning.GeneralizationBounds
