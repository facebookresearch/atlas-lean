/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

namespace InformationTheory

open Cslib.CodingTheory MeasureTheory

/-- **Local decoding of the Hadamard code.** The generator with entry `y j` encodes `x`
as the evaluation word `y ↦ ∑ j, x j * y j`. If the fraction of corrupt positions is at
most `δ < 1/4`, then, for every coordinate `i`, a uniformly sampled seed `y` and the two
queries at `y` and `y + Pi.single i 1` recover `x i` by addition in `ZMod 2` with
probability at least `1 - 2 * δ`. Relative distance is normalized by the block length
`2 ^ m`; its nonnegativity implies `0 ≤ δ`. The two queries need not be independent.

Sources: V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, draft of
August 26, 2025, Definition 2.6.2; S. Arora and B. Barak, *Computational Complexity:
A Modern Approach*, January 2007 web draft, Section 17.6.1. -/
theorem_wanted hadamardLocalDecoding
    (m : ℕ) (x : Fin m → ZMod 2) (w : (Fin m → ZMod 2) → ZMod 2)
    (i : Fin m) (δ : ℝ) (hδ : δ < 1 / 4)
    (hdist : (hammingDist w
      (LinearCode.encode (fun (j : Fin m) (y : Fin m → ZMod 2) => y j) x) : ℝ) /
        2 ^ m ≤ δ) :
    1 - 2 * δ ≤ (Measure.uniformOfFinset Finset.univ).real
      {y : Fin m → ZMod 2 | w y + w (y + Pi.single i 1) = x i}

end InformationTheory
