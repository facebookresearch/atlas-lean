/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.FellerGenealogy

/-!
# The genealogy of a Feller diffusion as a pure-birth forest

Fix a positive initial mass, drift `α` and an observation time `t > 0`. Record the ancestors
of the time-`t` mass at any finite sequence of chronological cuts starting at zero. Equality
of these forest laws records the genealogy at all finite resolutions, including which parent
has which children, not just the marginal number of ancestors at each cut. The semigroup's
Poisson ancestral families have independent exponential descendant masses and branch afresh
at the next cut. This is the branching construction on the left of both statements.

Source: Conrad J. Burden and Robert C. Griffiths, *Coalescence and sampling distributions for
Feller diffusions*, Theoretical Population Biology 155 (2024), 67–76,
[arXiv:2210.12894v2](https://arxiv.org/abs/2210.12894v2), §5, pp. 18–21.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MathlibExt.Probability.FellerGenealogy

namespace WantedExt.Probability.FellerGenealogy

/-- **Burden–Griffiths, Lemma 2.** At all cuts in `[0,t-s]` the time-`t` genealogy agrees
in law with a forest of reconstructed linear birth–death trees stopped at `t-s`, with the
rates of (19). Each *retained* founder has the law of one BD founder conditional on having
a descendant at `t-s`. The number of such founders is an independent Poisson count with the
Feller mean at `t`, not the initial mass rounded to an integer and not a fixed single founder.
In particular, the last cut is allowed to be `t-s` itself. -/
theorem_wanted reconstructed_cut_law (α s t : ℝ) (x : ℝ≥0) (hx : 0 < x)
    (hs : 0 < s) (hst : s < t) (cuts : List ℝ) (hcuts : (0 :: cuts).Pairwise (· < ·))
    (hT : ∀ v ∈ cuts, v ≤ t-s) :
    fellerForest α t cuts 0 x = poissonForest α t x
      (cond (bdFounder (birthRate α s) (deathRate α s) (t-s) cuts 0) {f | f ≠ .nil})

/-- **Burden–Griffiths, Theorem 3.** The time-`t` genealogy at every strictly preterminal
sequence of cuts has the forest law of independent pure-birth lineages with per-lineage rate
`birthRate α (t-u)` at forward time `u`. At zero drift this is `1/(t-u)`. Zero founders give
the empty genealogy; on survival the number of lineages escapes every finite bound as the
cut approaches `t` from below. The last assertion is the lower-tail formulation: the widths
of a surviving tree are nondecreasing. No cut is placed at the singular time `t`. -/
theorem_wanted pureBirth_genealogy_law (α t : ℝ) (x : ℝ≥0) (hx : 0 < x) (ht : 0 < t) :
    (∀ cuts : List ℝ, (0 :: cuts).Pairwise (· < ·) → (∀ v ∈ cuts, v < t) →
      fellerForest α t cuts 0 x = poissonForest α t x
        (yuleFounder (fun u => birthRate α (t-u)) cuts 0)) ∧
    (∀ k : ℕ, Tendsto (fun v => survivingWidthLaw α t x v (Iic k)) (𝓝[<] t) (𝓝 0))

end WantedExt.Probability.FellerGenealogy
