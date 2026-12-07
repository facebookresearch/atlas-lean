/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import MathlibExt.Probability.TotalVariationDistance

public section

namespace InformationTheory

open MathlibExt.Probability.TotalVariationDistance

/-- For `n ≥ 4`, a probability distribution on `n`-bit strings whose statistical distance
from uniform is at most `1 / n²` has Shannon entropy in bits at least `n - 2`.

Source: Yanyi Liu and Rafael Pass, "On One-way Functions and Kolmogorov Complexity",
IEEE 61st Annual Symposium on Foundations of Computer Science (FOCS), 2020,
Section 2.5, Lemma 2.2. -/
theorem_wanted shannonEntropyLowerBoundOfDistanceToUniform (n : ℕ) (hn : 4 ≤ n)
    (p : PMF (Fin n → Bool))
    (hδ : totalVariationDist p.toMeasure (PMF.uniformFintype (Fin n → Bool)).toMeasure ≤
      1 / (n : ℝ) ^ 2) :
    (n : ℝ) - 2 ≤ shannonEntropy p

end InformationTheory
