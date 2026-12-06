/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Disanto and Wiehe's cherry generating function

Source: Filippo Disanto and Thomas Wiehe, *Exact enumeration of cherries and pitchforks in
ranked trees under the coalescent model*, Mathematical Biosciences 242 (2013), 195–200,
[arXiv:1112.1295v3](https://arxiv.org/abs/1112.1295v3), equation (2) and Proposition 2.
The size variable marks leaves, not internal vertices. There is no order on the two children.
-/

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

namespace WantedExt.Biology.RankedTreeCherriesWanted

/-- **Probability of one ranked shape** (Disanto and Wiehe, equation (2)). For every
$m\ge 0$, let $t$ be an unordered ranked shape on $m+1$ leaves with $c$ cherries. Under random
joining the probability that the labeled history projects to this particular shape is
$2^{m-c}/m!$. The ranks of the $m$ internal vertices are retained; leaf labels are forgotten. -/
public theorem_wanted shapeProbability (m : ℕ) (t : RankedTreeShape (m + 1) 1) :
    ((randomJoining (m + 1)) {h : RankedHistory (m + 1) | h.rankedTreeShape = t}).toReal =
      (2 : ℝ) ^ (m - t.cherries) / m.factorial

/-- **Weighted cherry generating function** (Disanto and Wiehe, Proposition 2, equation (7)).
Let $F(x,z)$ mark cherries by $x$ and leaf sizes $n\ge 2$ by $z$, weighting shapes by their
random-joining probabilities. Set $x=1-u^2$ and $E=\exp(2uz)$. Then

$$
F(1-u^2,z)\big((u-1)E+1+u\big)=z(1-u^2)(E-1).
$$

This formal series identity over $\mathbb{Q}[u]$ clears the denominator without choosing an
analytic branch or dividing at $x=1$. -/
public theorem_wanted weightedSeries_closedForm :
    let u : Polynomial ℚ := Polynomial.X
    let x := 1 - u ^ 2
    let E := PowerSeries.rescale (2 * u) (PowerSeries.exp (Polynomial ℚ))
    let F := PowerSeries.map (Polynomial.compRingHom x) series
    F * (PowerSeries.C (u - 1) * E + PowerSeries.C (1 + u)) =
      PowerSeries.X * PowerSeries.C x * (E - 1)

/-- For $n>2$ leaves the mean number of cherries under random joining is $n/3$. Equivalently,
the average of the cherry count over the equiprobable ranked labeled histories is $n/3$
(Disanto and Wiehe, §3.1.2, p. 11). -/
public theorem_wanted mean_cherries (n : ℕ) (hn : 2 < n) :
    (∑ h : RankedHistory n, (h.cherries : ℚ)) / Fintype.card (RankedHistory n) = (n : ℚ) / 3

/-- For $n>6$ leaves the number of cherries under random joining has variance $2n/45$:
the mean squared deviation from $n/3$ over the equiprobable ranked labeled histories is $2n/45$
(Disanto and Wiehe, §3.1.2, p. 12). -/
public theorem_wanted variance_cherries (n : ℕ) (hn : 6 < n) :
    (∑ h : RankedHistory n, ((h.cherries : ℚ) - (n : ℚ) / 3) ^ 2) /
      Fintype.card (RankedHistory n) = 2 * (n : ℚ) / 45

/-- **Coincidence from the cherry polynomial** (Disanto and Wiehe, Proposition 1).
For $n\ge 2$, let $G_n(x)$ be the probability generating polynomial of the number of cherries
under random joining on $n$ leaves. The probability $p_n$ that two independent draws have the
same unordered ranked shape is

$$
p_n=\frac{2^{n-1}}{(n-1)!}\,G_n(1/2).
$$ -/
public theorem_wanted coincidence_eq_eval (n : ℕ) (hn : 2 ≤ n) :
    coincidence n = (2 : ℚ) ^ (n - 1) / (n - 1).factorial * (pgf n).eval (1 / 2)

end WantedExt.Biology.RankedTreeCherriesWanted
