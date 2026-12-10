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
* `costRatio`: the cost ratio, equal to $1$ at $0/0$ and to $+\infty$ at $x/0$ for $x>0$.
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

/-- **Ranking profile consistent with a pseudometric.**
Let $V$ be a voter type, $C$ a candidate type and $d$ a pseudometric on $V\sqcup C$.
A profile assigns each voter $v$ a strict total ranking $\succ_v$ of $C$. It is consistent with
$d$ if $d(v,a)<d(v,b)$ implies $a\succ_v b$ for every voter $v$ and all candidates $a,b$.

Source: introduced here, for the consistency of a preference profile with a pseudo-metric of
E. Anshelevich, O. Bhardwaj, E. Elkind, J. Postl and P. Skowron, *Approximating optimal social
choice under metric preferences*, Artificial Intelligence 264 (2018) 27–51 (the accepted
manuscript, read on the Oxford University Research Archive), Section 2, "Cardinal Metric Costs"
(p. 6 of the manuscript), which is stated there for finite sets of agents and alternatives,
profiles of total orders and pseudo-metrics on the union of the voters and candidates. -/
def IsConsistent (σ : Profile C V) (d : PseudoMetric (V ⊕ C) ℝ) : Prop :=
  ∀ (v : V) (a b : C), d (.inl v) (.inr a) < d (.inl v) (.inr b) → (σ v).lt a b

/-- **Social cost of a candidate.**
For a finite voter type $V$, a candidate type $C$, a pseudometric $d$ on $V\sqcup C$ and a
candidate $c\in C$, the social cost is $\mathrm{SC}(c,d)=\sum_{v\in V}d(v,c)$.

Source: introduced here, for the sum-of-distances objective of E. Anshelevich, O. Bhardwaj,
E. Elkind, J. Postl and P. Skowron, *Approximating optimal social choice under metric
preferences*, Artificial Intelligence 264 (2018) 27–51 (the accepted manuscript, read on the
Oxford University Research Archive), Section 2, "Social Cost and Distortion" (p. 6 of the
manuscript), which is stated there for a finite set of alternatives and pseudo-metrics
on the union of the voters and candidates. -/
def socialCost [Fintype V] (d : PseudoMetric (V ⊕ C) ℝ) (c : C) : ℝ :=
  ∑ v, d (.inl v) (.inr c)

/-- **Extended cost ratio with a zero-denominator convention.**
For $x,y\in[0,\infty]$, the ratio is $1$ if $x=y=0$ and the extended nonnegative real
quotient $x/y$ otherwise. It is $+\infty$ for $x>0$ and $y=0$, and $0$ for $y=+\infty$.

Source: introduced here, for the convention for the quotient of social costs of E. Anshelevich,
O. Bhardwaj, E. Elkind, J. Postl and P. Skowron, *Approximating optimal social choice under
metric preferences*, Artificial Intelligence 264 (2018) 27–51 (the accepted manuscript, read on
the Oxford University Research Archive), Section 2, Definition 3 and its convention for a least
social cost of $0$ (p. 7 of the manuscript), which is stated there for the largest social cost of
a winner and a least social cost $0$: the quotient is $1$ if every winner has social cost $0$,
and $+\infty$ otherwise. -/
noncomputable def costRatio (x y : ℝ≥0∞) : ℝ≥0∞ :=
  if x = 0 ∧ y = 0 then 1 else x / y

/-- **Metric distortion of a deterministic voting rule.**
Let $V$ be a finite voter type and $C$ a candidate type. A rule $f$ assigns a candidate to each
profile $\sigma$ of strict total rankings of $C$ by the voters. Its distortion is the supremum
over all such $\sigma$ and all consistent pseudometrics $d$ on $V\sqcup C$ of
$\mathrm{SC}(f(\sigma),d)/\inf_{c\in C}\mathrm{SC}(c,d)$. Here $\mathrm{SC}$ is the sum of voter
distances, and the ratio is taken in $[0,\infty]$ with $0/0=1$ and $x/0=+\infty$ for $x>0$.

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

/-- **Metric distortion of a randomized voting rule.**
Let $V$ and $C$ be finite voter and candidate types. A rule $f$ assigns a probability mass
function on $C$ to each profile $\sigma$ of strict total rankings of $C$ by the voters. Write
$S_d(c)=\sum_{v\in V}d(v,c)$ for the social cost of candidate $c$ in a pseudometric $d$ on
$V\sqcup C$. The distortion is the supremum over all such profiles and all pseudometrics
consistent with them of $(\sum_{c\in C}f(\sigma)(c)S_d(c))/\inf_{c\in C}S_d(c)$. The ratio
is taken in $[0,\infty]$ with $0/0=1$ and $x/0=+\infty$ for $x>0$.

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
