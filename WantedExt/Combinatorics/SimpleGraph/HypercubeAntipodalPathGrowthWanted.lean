/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Combinatorics.SimpleGraph.HypercubeAntipodalPathCount

/-!
# Growth of the number of self-avoiding hypercube paths

* Julien Berestycki, Éric Brunet, and Zhan Shi, *Accessibility percolation with backsteps*,
  ALEA **14** (2017), <https://doi.org/10.30757/ALEA.v14-04>.
  Theorem 4 and its proof in §3 of the preprint <https://arxiv.org/abs/1401.6894>.
-/

@[expose] public section

open Filter Topology

namespace SimpleGraph

/-- If `aₙ` counts all self-avoiding paths between opposite corners of the `n`-cube, then
`log (log aₙ) / n` tends to `log 2`. More precisely, for some positive constants `c` and `c'`,
one has `c ≤ log aₙ / 2^n ≤ c' * log n` for all sufficiently large `n`. In particular, `aₙ > 1`
eventually, so both logarithms in the limit have positive arguments. -/
theorem_wanted tendsto_log_log_hypercubeAntipodalPathCount :
    Tendsto (fun n : ℕ => Real.log (Real.log (hypercubeAntipodalPathCount n)) / n)
      atTop (𝓝 (Real.log 2)) ∧
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ᶠ n : ℕ in atTop,
      1 < hypercubeAntipodalPathCount n ∧
      c ≤ Real.log (hypercubeAntipodalPathCount n) / (2 : ℝ) ^ n ∧
      Real.log (hypercubeAntipodalPathCount n) / (2 : ℝ) ^ n ≤ c' * Real.log n

end SimpleGraph
