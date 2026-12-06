/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.Hypergeometric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace SimpleGraph

open Classical in
/-- **Concentration of the number of later-processed neighbors under a random order.**
For all sufficiently large `n`, uniformly over simple graphs on `n` vertices, vertices `v`, and
ranks `r + 1 > 40 n log n / (degree v + 1)`, the conditional probability that fewer than
`degree v * (r + 1) / (2 n)` neighbors have smaller rank, given `π v = r`, is at most
`n ^ (-2.4)` for a uniformly random permutation `π`.

Vertices are represented by `Fin n`, which covers every finite graph up to relabeling;
decidable adjacency supplies the finite-degree API. The paper's one-based rank is
`(π v : ℝ) + 1`. The ratio counts permutations satisfying both the exact-rank condition and
the lower-tail event, divided by those satisfying the exact-rank condition. Its denominator
is positive because a permutation sending `v` to `r` exists. Processing in decreasing rank
order makes neighbors with smaller rank later processed.

Source: S. Assadi and H. Yazdanyar, *Simple Sublinear Algorithms for (Delta+1) Vertex Coloring
via Asymmetric Palette Sparsification*, SOSA (2025); TheoretiCS 5 (2026), Article 3,
Claim 1 and Proof 3.4, arXiv:2502.17629. -/
theorem_wanted laterProcessedNeighborsConcentration :
    ∃ n₀ : ℕ, ∀ (n : ℕ) (hn : n₀ ≤ n),
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v r : Fin n)
        (hrank : 40 * (n : ℝ) * Real.log (n : ℝ) / ((G.degree v : ℝ) + 1) < (r : ℝ) + 1),
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            π v = r ∧
              (((G.neighborFinset v).filter fun u => π u < π v).card : ℝ) <
                (G.degree v : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ))).card : ℝ) /
            ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v = r).card : ℝ) ≤
              (n : ℝ) ^ (-(2.4 : ℝ))

end SimpleGraph
