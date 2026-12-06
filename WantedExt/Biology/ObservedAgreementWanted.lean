/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.PhredQuality
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

namespace WantedExt.Biology.ObservedAgreementWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.ComputationalBiology.PhredQuality
open Domains.Biology.StatisticalGenetics.ReadMixtureContamination
open scoped NNReal

/-- Two independent calls at the same nucleotide position, with fixed true base `t`, agree
with probability `(1 - ex) * (1 - ey) + ex * ey / 3` and disagree with probability
`ex + ey - (4 / 3) * ex * ey`. Conditional on agreement of positive probability, their shared
call is correct with probability
`((1 - ex) * (1 - ey)) / ((1 - ex) * (1 - ey) + ex * ey / 3)`.

Bases are `Fin 4`, ordered A, C, G, T. The probability measure is the law for the fixed true
base, so independence here means independence given `t`. Each marginal is the mixture of a
correct call and the existing uniform law on the other three bases. The errors lie in `(0, 1]`
and their nonnegative finite Phred qualities satisfy `phredScore ex = Qx` and
`phredScore ey = Qy`; integer qualities are included by coercion. Measurability makes the call
events measurable, and positive agreement is required only for the conditional probability.

Source: J. Zhang, K. Kobert, T. Flouri and A. Stamatakis, "PEAR: a fast and accurate Illumina
Paired-End reAd mergeR", Bioinformatics 30(5) (2014), 614–620, Section 2.1,
https://doi.org/10.1093/bioinformatics/btt593. -/
public theorem_wanted measureReal_agreement_mismatch_and_cond_correct
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : Fin 4) (X Y : Ω → Fin 4) (Qx Qy : ℝ≥0) (ex ey : ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    (hex : ex ∈ Set.Ioc 0 1) (hey : ey ∈ Set.Ioc 0 1)
    (hQx : phredScore ex = (Qx : ℝ)) (hQy : phredScore ey = (Qy : ℝ))
    (hXlaw : ∀ b : Fin 4, μ.real {ω | X ω = b} =
      (1 - ex) * alleleCallProb t false b + ex * alleleCallProb t true b)
    (hYlaw : ∀ b : Fin 4, μ.real {ω | Y ω = b} =
      (1 - ey) * alleleCallProb t false b + ey * alleleCallProb t true b) :
    μ.real {ω | X ω = Y ω} = (1 - ex) * (1 - ey) + ex * ey / 3 ∧
      μ.real {ω | X ω ≠ Y ω} = ex + ey - (4 / 3 : ℝ) * ex * ey ∧
      (0 < μ.real {ω | X ω = Y ω} →
        (cond μ {ω | X ω = Y ω}).real {ω | X ω = t} =
          ((1 - ex) * (1 - ey)) / ((1 - ex) * (1 - ey) + ex * ey / 3))

end WantedExt.Biology.ObservedAgreementWanted
