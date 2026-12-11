/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Cslib.BennettGillWanted

open MeasureTheory Cslib.Complexity.Classes

/-- **Bennett–Gill random-oracle separation.** For a uniformly random oracle
$A \subseteq \{0,1\}^*$, $\mathrm{P}^A \ne \mathrm{NP}^A$ with probability one.
An oracle is its Boolean membership function on finite bitstrings; its law is
the product of independent fair Boolean measures, and probability one means
almost everywhere for this product measure.

Source: C. H. Bennett and J. Gill, "Relative to a random oracle A,
P^A ≠ NP^A ≠ coNP^A with probability 1", *SIAM Journal on Computing*
10(1):96–113 (1981), Theorem 1, https://doi.org/10.1137/0210008. -/
theorem_wanted bennett_gill :
    ∀ᵐ (A : List Bool → Bool) ∂(Measure.infinitePi
      (fun _ : List Bool =>
        ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩)),
      PWithOracle A ≠ NPWithOracle A

end Cslib.BennettGillWanted
