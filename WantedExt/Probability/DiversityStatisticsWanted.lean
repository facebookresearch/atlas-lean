/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer sequences for diversity statistics

Statements from Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics", *Journal
of Integer Sequences* 29 (2026), Article 26.1.5
(<https://cs.uwaterloo.ca/journals/JIS/VOL29/Rosenberg/rosen5.html>).

A sample of size `N` is recorded by its list of type
counts. The Gini-Simpson index is `1 - ∑ (a / N)^2`, so
its number of distinct values `γ(N)` equals the number
of distinct values of `∑ a^2`; the Shannon index is
`-∑ (a / N) log (a / N)` and `σ(N)` counts its distinct
values. The bounds on `γ` were verified by partition
enumeration for `N ≤ 30`.

Propositions 1 and 2 (bounds quoted from Rosenberg and
from Aw and Rosenberg) and Theorem 3 use the paper's
bounding functions `M_min`, `M_max`, `S_min`, `S_max`
(Eqs. (1)-(4) of Section 2), here `diversityMmin`,
`diversityMmax`, `diversitySmin`, `diversitySmax`.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Basic
public import MathlibExt.Probability.DiversityStatistics
public import MathlibExt.Probability.DiversityShannonBounds
public import MathlibExt.Probability.GiniSimpsonAsymptotics
public import MathlibExt.Probability.GiniSimpsonTriangular

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Probability.DiversityStatisticsWanted

/-- **Proposition 1** (quoted from Rosenberg, Thm. 2.7): for a
probability vector `p` on `I ≥ 2` cells with at least two
nonzero entries, `J = ∑ p_i^2` and `M = max p_i`,
`M_min(J) ≤ M ≤ M_max(J)`.

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics", Journal of
Integer Sequences 29 (2026), Article 26.1.5, Proposition 1 (`jis-2026-26.1.5-prop-1`). `M` is any
greatest value of `p`. -/
theorem_wanted diversityMmin_le_max_le_diversityMmax {I : ℕ} (hI : 2 ≤ I) (p : Fin I → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hp2 : ∃ i j, i ≠ j ∧ p i ≠ 0 ∧ p j ≠ 0)
    (M : ℝ) (hM : IsGreatest (Set.range p) M) :
    diversityMmin (∑ i, p i ^ 2) ≤ M ∧ M ≤ diversityMmax I (∑ i, p i ^ 2)

end MathlibExt.Probability.DiversityStatisticsWanted
