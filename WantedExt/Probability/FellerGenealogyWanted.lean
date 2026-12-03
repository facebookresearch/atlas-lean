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
of these forest laws records parentage at each resolution, but does not itself couple the
resolutions. The projectivity statement contracts an inserted layer of a joint mass–forest
observation. The process statement asks for one probability law on compatible forest histories
and continuous mass paths; it does not assume the existence of that law.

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

/-- Projective compatibility of the independent-family construction. Inserting any one
strictly preterminal cut and then deleting it gives the original joint law, not just the
same count distribution. This includes deletion of the last cut before observation. -/
theorem_wanted fellerObservation_projective (α t : ℝ) (x : ℝ≥0) (ht : 0 < t) (hx : 0 < x)
    (a b : List ℝ) (v : ℝ) (hc : ValidCuts t (a ++ v :: b)) :
    (fellerObservation α t (a ++ v :: b) 0 x).map (forgetObservation a.length) =
      fellerObservation α t (a ++ b) 0 x

/-- **Burden–Griffiths, Theorem 3, process formulation.** One law realizes a continuous
Feller mass path on `[0,t]` and a history that commutes with deletion of every intermediate
cut on each outcome. Its joint cut laws are independently specified by the Poisson–Erlang
branching construction, *including masses of lineages later pruned*. Its forest coordinates
have both that construction's forest law and the time-changed Yule law. Simultaneously at
all valid grids the forest is nonempty exactly on survival of the same terminal mass.
On this event the lineage count of that history tends to infinity almost surely from the
left; this is not just convergence of marginal probabilities. The path is started at `x`
and the Yule process has per-lineage intensity `birthRate α (t-u)` (critical: `1/(t-u)`).

The common realization and its compatibility are proof obligations, not a property inferred
from the normalization of separate cut laws. Coordinates outside `[0,t]` are immaterial. -/
theorem_wanted pureBirth_genealogy_law (α t : ℝ) (x : ℝ≥0) (hx : 0 < x) (ht : 0 < t) :
    ∃ P : Measure (MassPath t × History t), IsProbabilityMeasure P ∧
      (∀ l, ValidCuts t l →
        P.map (fun ω => observe ω l) = fellerObservation α t l 0 x ∧
        P.map (fun ω => (observe ω l).2) = massGrid α t l 0 x ∧
        P.map (fun ω => ω.2.val l) = fellerForest α t l 0 x ∧
        P.map (fun ω => ω.2.val l) = poissonForest α t x
          (yuleFounder (fun u => birthRate α (t-u)) l 0)) ∧
      (∀ᵐ ω ∂P, ω.1.val 0 = x ∧
        (∀ l, ValidCuts t l → (ω.2.val l ≠ .nil ↔ 0 < ω.1.val t)) ∧
        (0 < ω.1.val t → Tendsto ω.2.lineages (𝓝[<] t) atTop))

end WantedExt.Probability.FellerGenealogy
