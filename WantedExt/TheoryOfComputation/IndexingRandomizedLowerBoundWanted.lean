/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.TheoryOfComputation.OneWayCommunicationComplexityWanted
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

namespace Cslib.IndexingRandomizedLowerBoundWanted

open Cslib.OneWayCommunicationComplexityWanted

/-- **One-way randomized lower bound for Indexing.** For every `n ≥ 1` and
`0 ≤ ε < 1/2`, the total function `INDEXₙ(x, i) = x i`, with
`x : Fin n → Bool` and `i : Fin n`, has worst-case public-coin one-way
communication complexity at least `(1 - H₂(ε)) * n`, measured in Alice's bits.
Here `H₂(ε) = Real.binEntropy ε / Real.log 2` is binary entropy in bits,
with the convention `0 * log 0 = 0`.

Sources: F. Ablayev, "Lower bounds for one-way probabilistic communication complexity
and their application to space complexity", *Theoretical Computer Science*
157(2):139–159, 1996, https://doi.org/10.1016/0304-3975(95)00157-3.
I. Kremer, N. Nisan, and D. Ron, "On randomized one-round communication complexity",
*Computational Complexity* 8(1):21–49, 1999, Theorem 3.2,
https://doi.org/10.1007/s000370050018. -/
theorem_wanted oneWayRandComplexity_indexing_lower_bound
    (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    (1 - Real.binEntropy ε / Real.log 2) * (n : ℝ) ≤
      (oneWayRandComplexity (fun (x : Fin n → Bool) (i : Fin n) => x i) Set.univ ε : ℝ)

end Cslib.IndexingRandomizedLowerBoundWanted
