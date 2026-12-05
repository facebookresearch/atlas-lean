/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.UniformSparsestCut
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Goemans–Linial gap for uniform sparsest cut

The Goemans–Linial semidefinite relaxation of uniform sparsest cut has an
integrality gap that grows at least as fast as `√(log n) / (log log n)³` along a
sequence of instances: the integral optimum over that of the relaxation, with unit demands
on every unordered pair and squared Euclidean distances satisfying the triangle
inequalities, is eventually at least `c * √(log n) / (log log n)³` for one
absolute `c > 0`.
-/

@[expose] public section

namespace Cslib.GoemansLinialGapWanted

open Filter
open Cslib.Algorithms.Lean.UniformSparsestCut

/-- **Goemans–Linial gap for uniform sparsest cut.** There is an absolute constant
`c > 0` and capacities `C j` of orders `n j ≥ 2` with `n j → ∞` and positive
Goemans–Linial value, such that eventually the ratio of the uniform sparsest-cut
optimum to the Goemans–Linial value satisfies
`OPT (C j) / glValue (C j) ≥ c * √(log n j) / (log (log n j))³`.

The cut ratio sums over directed crossing pairs and every unordered pair carries
unit demand, following the cited source.

Sources: the comparator statement `OAI.UniformSparsestCut.mainGap`
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniformSparsestCut.lean)
and its scope note
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/117.md),
for the paper *Near-square-root logarithmic integrality gaps for uniform
sparsest cut*. -/
public theorem_wanted goemansLinialGap_wanted :
    ∃ c : ℝ, 0 < c ∧
      ∃ n : ℕ → ℕ, ∃ C : (j : ℕ) → Capacity (n j),
        (∀ j, 2 ≤ n j) ∧
        Tendsto n atTop atTop ∧
        (∀ j, 0 < glValue (C j)) ∧
        ∀ᶠ j in atTop,
          c * Real.sqrt (Real.log (n j : ℝ)) / (Real.log (Real.log (n j : ℝ))) ^ 3 ≤
            OPT (C j) / glValue (C j)

end Cslib.GoemansLinialGapWanted
