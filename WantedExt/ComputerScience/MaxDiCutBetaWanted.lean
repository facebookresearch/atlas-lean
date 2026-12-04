/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Optimization.MaxDiCutRelaxation

/-!
# The MAX-DICUT constant β

Statements from Goemans and Williamson, "Improved approximation algorithms for maximum cut
and satisfiability problems using semidefinite programming", *J. ACM* 42(6) (1995), §7.3,
pp. 1138–1140. The per-arc bound uses the deterministic angle expression; the probability
identity and the full approximation algorithm are separate results.
-/

namespace MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut

/-- The infimum defining β is attained on the half-open angle interval, and β is strictly
larger than `0.79607` (Goemans–Williamson, §7.3, pp. 1138–1139). -/
public theorem_wanted isLeast_beta_and_lt :
    IsLeast (betaRatio '' betaDomain) beta ∧ (0.79607 : ℝ) < beta

/-- Goemans–Williamson Lemma 7.3.2 (p. 1139), applied to the reference vector, the tail vector,
and the negative of the head vector. This is a per-arc inequality, not a ratio; it also states
the bound when the arc's relaxation contribution is zero or negative. -/
public theorem_wanted beta_mul_arcScore_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r u v : E) (hr : ‖r‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    beta * arcScore (inner ℝ r u) (inner ℝ r v) (inner ℝ u v) ≤
      1 - (Real.arccos (inner ℝ r u) + Real.arccos (-(inner ℝ r v)) +
        Real.arccos (-(inner ℝ u v))) / (2 * Real.pi)

end MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut
