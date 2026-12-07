/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.Arrow
public import Mathlib.Topology.MetricSpace.BundledFun
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Basic.ENNReal.Inv

/-!
# Metric elections and the distortion of a voting rule

Voters `V` and candidates `C` sit in a pseudometric space: a pseudometric `d` on `V ⊕ C`,
Mathlib's bundled `PseudoMetric (V ⊕ C) ℝ`, whose values are nonnegative (`PseudoMetric.nonneg`)
and may vanish between distinct points. A ranking profile `σ : Profile C V` gives each voter a
strict total order on `C`, with `(σ v).lt a b` read as "`v` ranks `a` above `b`". The profile is
consistent with `d` (`IsConsistent`) when `d(v, a) < d(v, b)` forces `v` to rank `a` above `b`.
The social cost of a candidate is `SC(c, d) = ∑_v d(v, c)` (`socialCost`). The distortion of a
voting rule is the worst case, over the profiles and the pseudometrics consistent with them, of
the social cost of the rule's choice over the least social cost of a candidate, in `[0, ∞]`, with
`0 / 0 = 1` and `x / 0 = ∞` for `x ≠ 0` (`costRatio`). For a deterministic rule it is
`distortion`; for a randomized rule, whose choice is a probability mass function on `C`, the
numerator is the expected social cost (`randomizedDistortion`).

## Main definitions

* `IsConsistent`: a ranking profile consistent with a pseudometric.
* `socialCost`: the social cost of a candidate.
* `costRatio`: the ratio in `[0, ∞]` with `0 / 0 = 1` and `x / 0 = ∞`.
* `distortion`: the metric distortion of a deterministic voting rule.
* `randomizedDistortion`: the metric distortion of a randomized voting rule.

## Implementation notes

The union `V ∪ C` of voters and candidates is the disjoint union `V ⊕ C`: a voter and a candidate
at the same point are two points at distance `0`. Profiles are this library's
`MathlibExt.GameTheory.SocialChoice.ArrowWanted.Profile`, as for the Copeland score and the
uncovered set. The least social cost is the infimum `⨅ c, SC(c, d)` in `[0, ∞]`, the minimum
when `C` is finite and nonempty. Every profile is consistent with the zero pseudometric `⊥`, at
which every social cost is `0`; so the inner suprema are over nonempty sets, and for nonempty `C`
the distortion of every rule is at least `1`, as a test checks.

The definitions take more general inputs than their sources. Anshelevich, Bhardwaj, Elkind, Postl
and Skowron take finite sets of agents and alternatives, rankings that are total orders, a
pseudo-metric `d : (N ∪ A)² → ℝ≥0`, and voting rules that output a non-empty set of winners, with
the largest social cost of a winner as the numerator; they define the distortion of a rule on a
profile, the inner supremum, and set the quotient to `1` if every winner has social cost `0`, and
to `+∞` otherwise, when the least social cost is `0` (Section 2, Definition 3 and its convention
for a least social cost of `0`). Here `C` may be
any type in `IsConsistent`, `socialCost` and `distortion`, and rules choose one candidate.
Anshelevich and Postl take randomized social choice functions from profiles to probability
distributions on a finite set of alternatives, with the expected social cost as the numerator
(Section 2); they state no convention for a zero denominator, and `randomizedDistortion` uses
`costRatio`.

## References

* E. Anshelevich, O. Bhardwaj, E. Elkind, J. Postl and P. Skowron, *Approximating optimal social
  choice under metric preferences*, Artificial Intelligence 264 (2018) 27–51 (the accepted
  manuscript, read on the Oxford University Research Archive): Section 2, "Social Choice with
  Ordinal Preferences" (p. 5 of the manuscript), "Cardinal Metric Costs" and "Social Cost and
  Distortion" (p. 6), and Definition 3 (p. 7).
* E. Anshelevich and J. Postl, *Randomized social choice functions under metric preferences*,
  Journal of Artificial Intelligence Research 58 (2017) 797–827 (the arXiv version
  1512.07590v2, read on arXiv): Section 2, "Preliminaries" (pp. 6–7 of that version).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.MetricDistortion

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open scoped ENNReal

variable {V C : Type*}

/-- **Ranking profile consistent with a pseudometric.** For types `V` and `C`, a profile
`σ : Profile C V` and a pseudometric `d` on `V ⊕ C`, writing `a ≻_v b` for `(σ v).lt a b`,
the profile `σ` is consistent with `d` when, for all `v : V` and `a b : C`,

$$d(v, a) < d(v, b) \implies a \succ_v b.$$

Source: introduced here, for the consistency of a preference profile with a pseudo-metric of
E. Anshelevich, O. Bhardwaj, E. Elkind, J. Postl and P. Skowron, *Approximating optimal social
choice under metric preferences*, Artificial Intelligence 264 (2018) 27–51 (the accepted
manuscript, read on the Oxford University Research Archive), Section 2, "Cardinal Metric Costs"
(p. 6 of the manuscript), which is stated there for finite sets of agents and alternatives,
profiles of total orders and pseudo-metrics `d : (N ∪ A)² → ℝ≥0`. -/
def IsConsistent (σ : Profile C V) (d : PseudoMetric (V ⊕ C) ℝ) : Prop :=
  ∀ (v : V) (a b : C), d (.inl v) (.inr a) < d (.inl v) (.inr b) → (σ v).lt a b

/-- **Social cost of a candidate.** For a finite type `V`, a type `C`, a pseudometric `d` on
`V ⊕ C` and `c : C`,

$$\mathrm{SC}(c, d) = \sum_{v \in V} d(v, c).$$

Source: introduced here, for the sum objective `SC_Σ(X, d)` of E. Anshelevich, O. Bhardwaj,
E. Elkind, J. Postl and P. Skowron, *Approximating optimal social choice under metric
preferences*, Artificial Intelligence 264 (2018) 27–51 (the accepted manuscript, read on the
Oxford University Research Archive), Section 2, "Social Cost and Distortion" (p. 6 of the
manuscript), which is stated there for a finite set of alternatives and pseudo-metrics
`d : (N ∪ A)² → ℝ≥0`. -/
def socialCost [Fintype V] (d : PseudoMetric (V ⊕ C) ℝ) (c : C) : ℝ :=
  ∑ v, d (.inl v) (.inr c)

/-- **Ratio with the conventions `0 / 0 = 1` and `x / 0 = ∞`.** For `x y : ℝ≥0∞`,

`costRatio x y = 1` if `x = 0` and `y = 0`, and `costRatio x y = x / y` otherwise,

the quotient in `[0, ∞]`, in which `x / 0 = ∞` for `x ≠ 0`.

Source: introduced here, for the convention for the quotient of social costs of E. Anshelevich,
O. Bhardwaj, E. Elkind, J. Postl and P. Skowron, *Approximating optimal social choice under
metric preferences*, Artificial Intelligence 264 (2018) 27–51 (the accepted manuscript, read on
the Oxford University Research Archive), Section 2, Definition 3 and its convention for a least
social cost of `0` (p. 7 of the manuscript), which is stated there for the largest social cost of
a winner and a least social cost `0`: the quotient is `1` if every winner has social cost `0`,
and `+∞` otherwise. -/
noncomputable def costRatio (x y : ℝ≥0∞) : ℝ≥0∞ :=
  if x = 0 ∧ y = 0 then 1 else x / y

/-- **Metric distortion of a deterministic voting rule.** For a finite type `V`, a type `C` and
a voting rule `f : Profile C V → C`,

$$\mathrm{dist}(f) = \sup_{\sigma} \; \sup_{d \text{ consistent with } \sigma}
  \frac{\mathrm{SC}(f(\sigma), d)}{\inf_{c \in C} \mathrm{SC}(c, d)} \in [0, \infty],$$

where `σ` ranges over the profiles, `d` over the pseudometrics on `V ⊕ C` with which `σ` is
consistent (`IsConsistent`), `SC` is `socialCost`, and the quotient is `costRatio` of the two
costs in `[0, ∞]`: `0 / 0 = 1` and `x / 0 = ∞` for `x ≠ 0`.

Source: introduced here, for the distortion of a voting rule of E. Anshelevich, O. Bhardwaj,
E. Elkind, J. Postl and P. Skowron, *Approximating optimal social choice under metric
preferences*, Artificial Intelligence 264 (2018) 27–51 (the accepted manuscript, read on the
Oxford University Research Archive), Section 2, Definition 3 (p. 7 of the manuscript), which is
stated there profile by profile, as the inner supremum, for finite sets of agents and
alternatives and for voting rules that output a non-empty set of winners, with the largest social
cost of a winner as the numerator. -/
noncomputable def distortion [Fintype V] (f : Profile C V → C) : ℝ≥0∞ :=
  ⨆ (σ : Profile C V) (d : PseudoMetric (V ⊕ C) ℝ) (_ : IsConsistent σ d),
    costRatio (ENNReal.ofReal (socialCost d (f σ))) (⨅ c, ENNReal.ofReal (socialCost d c))

/-- **Metric distortion of a randomized voting rule.** For finite types `V` and `C` and a voting
rule `f : Profile C V → PMF C` choosing a probability mass function on `C`,

$$\mathrm{dist}(f) = \sup_{\sigma} \; \sup_{d \text{ consistent with } \sigma}
  \frac{\sum_{c \in C} f(\sigma)(c) \, \mathrm{SC}(c, d)}{\inf_{c \in C} \mathrm{SC}(c, d)}
  \in [0, \infty],$$

where `σ` ranges over the profiles, `d` over the pseudometrics on `V ⊕ C` with which `σ` is
consistent (`IsConsistent`), `SC` is `socialCost`, and the quotient is `costRatio` of the two
costs in `[0, ∞]`: `0 / 0 = 1` and `x / 0 = ∞` for `x ≠ 0`.

Source: introduced here, for the distortion of a randomized social choice function of
E. Anshelevich and J. Postl, *Randomized social choice functions under metric preferences*,
Journal of Artificial Intelligence Research 58 (2017) 797–827 (the arXiv version 1512.07590v2,
read on arXiv), Section 2, "Preliminaries" (pp. 6–7 of that version), which is stated there
profile by profile, as the inner supremum, for finite sets of agents and alternatives, with the
expected social cost as the numerator and no convention for a zero denominator. -/
noncomputable def randomizedDistortion [Fintype V] [Fintype C] (f : Profile C V → PMF C) :
    ℝ≥0∞ :=
  ⨆ (σ : Profile C V) (d : PseudoMetric (V ⊕ C) ℝ) (_ : IsConsistent σ d),
    costRatio (∑ c, f σ c * ENNReal.ofReal (socialCost d c))
      (⨅ c, ENNReal.ofReal (socialCost d c))

end MathlibExt.GameTheory.SocialChoice.MetricDistortion
