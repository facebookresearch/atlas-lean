/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.FreeBasisGrowth
public import MathlibExt.GroupTheory.IntWordMetric

/-!
# Growth of a free group with respect to a free basis
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupGrowthWanted

open MathlibExt.GroupTheory.FinitelyGeneratedBranchGroupsKourovka15Problem14Wanted
  (HasExponentialGrowth)

/-- **Growth of a free group with respect to a free basis.** For a basis indexed by `Fin n`
with `n ≥ 2`, the word-ball growth is both `1 + 2n ∑ j < r, (2n - 1)^j` and
`1 + n / (n - 1) ((2n - 1)^r - 1)`, and its reciprocal-radius roots converge to `2n - 1`.
Such groups have exponential growth. For the infinite cyclic group with its standard generator,
the growth is `2r + 1` and these roots converge to `1`. The finite index type records finite rank;
the closed form and roots are interpreted over the reals.

Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg, summer semester 2022,
version of July 29, 2022, Examples 5.1.2, 5.2.7 and 5.4.2,
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
theorem_wanted growth_freeGroupBasis :
    (∀ (n : ℕ) (G : Type*) [Group G] (b : FreeGroupBasis (Fin n) G) (hn : 2 ≤ n),
      let P := b.toGenerators
      (∀ r : ℕ,
        P.growth r = 1 + 2 * n * (∑ j ∈ Finset.range r, (2 * n - 1) ^ j) ∧
        (P.growth r : ℝ) =
          1 + (n : ℝ) / ((n : ℝ) - 1) * ((2 * (n : ℝ) - 1) ^ r - 1)) ∧
      Filter.Tendsto (fun r : ℕ => (P.growth r : ℝ) ^ ((1 : ℝ) / r))
        Filter.atTop (nhds (2 * (n : ℝ) - 1)) ∧
      HasExponentialGrowth G) ∧
    (∀ r : ℕ, Group.Generators.intGenerators.growth r = 2 * r + 1) ∧
    Filter.Tendsto
      (fun r : ℕ => (Group.Generators.intGenerators.growth r : ℝ) ^ ((1 : ℝ) / r))
      Filter.atTop (nhds 1)

end MathlibExt.GroupTheory.FreeGroupGrowthWanted
