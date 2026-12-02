/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/SecondKahnKalai.lean`, lines 38–54
(`openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`).
Original copyright notice: none stated in the source file.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
Adapted portion: the probability, expectation and threshold definitions.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

/-!
# Containment and expectation thresholds for binomial random graphs

The host graph has vertex set `Fin n` and follows Mathlib's independent-edge law
`SimpleGraph.binomialRandom`. Copies are unlabelled and need not be induced.
-/

open MeasureTheory unitInterval

namespace SimpleGraph

variable {V : Type*}

/-- The probability that `G(n, p)` contains at least one copy of `H`, not necessarily induced. -/
@[expose] public noncomputable def binomialContainmentProbability
    (n : ℕ) (p : I) (H : SimpleGraph V) : ℝ :=
  (binomialRandom (Fin n) p).real {G | 0 < G.copyCount H}

/-- The expected number of unlabelled copies of `H` in `G(n, p)`, not necessarily induced. -/
@[expose] public noncomputable def binomialExpectedCopies
    (n : ℕ) (p : I) (H : SimpleGraph V) : ℝ :=
  ∫ G, (G.copyCount H : ℝ) ∂(binomialRandom (Fin n) p)

/-- The infimum of densities in `[0, 1]` at which containment has probability at least `1/2`.
If no density qualifies, the defining set is empty and Lean's real `sInf` returns `0`. -/
@[expose] public noncomputable def containmentThreshold (n : ℕ) (H : SimpleGraph V) : ℝ :=
  sInf (Subtype.val '' {p : I | (1 / 2 : ℝ) ≤ binomialContainmentProbability n p H})

/-- The infimum of densities in `[0, 1]` at which every subgraph of `H` has expected copy count
at least `1/2`. Each subgraph is counted on its own vertex set, including any isolated vertices.
If no density qualifies, the defining set is empty and Lean's real `sInf` returns `0`. -/
@[expose] public noncomputable def subgraphExpectationThreshold
    (n : ℕ) (H : SimpleGraph V) : ℝ :=
  sInf (Subtype.val '' {p : I | ∀ F : H.Subgraph, (1 / 2 : ℝ) ≤ binomialExpectedCopies n p F.coe})

end SimpleGraph
