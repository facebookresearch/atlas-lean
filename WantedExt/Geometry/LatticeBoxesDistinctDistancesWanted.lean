/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Geometry.Metric

@[expose] public section

namespace WantedExt.Geometry.LatticeBoxesDistinctDistancesWanted

/-- **Lattice boxes bound the minimum distance count from above.** For each dimension
`d ≥ 3`, there is a constant `C > 0`, depending only on `d`, such that every `n ≥ 1`
admits exactly `n` distinct points in Euclidean `ℝ^d` determining at most `C * n^(2/d)`
distinct distances, including zero. Since `distinctDistances` excludes zero and the set
is nonempty, the including-zero count is `distinctDistances points + 1`.
The exact instance `d = 3` gives exponent `2/3`.

Source: J. Solymosi and V. H. Vu, *Near optimal bounds for the Erdős distinct distances
problem in high dimensions*, Combinatorica 28 (2008), 113–125, §1, p. 113,
https://doi.org/10.1007/s00493-008-2099-1. -/
public theorem_wanted latticeBoxesDistinctDistances_upperBound :
  ∀ d : ℕ, 3 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ points : Finset (EuclideanSpace ℝ (Fin d)), points.card = n ∧
      (distinctDistances points : ℝ) + 1 ≤ C * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ))

end WantedExt.Geometry.LatticeBoxesDistinctDistancesWanted
