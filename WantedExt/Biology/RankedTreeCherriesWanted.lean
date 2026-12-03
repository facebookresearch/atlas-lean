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

/-- **Shape probability** (equation (2)). Sum the probabilities of all labeled histories
projecting to one shape; forgetting the labels does not make shapes equiprobable. -/
public theorem_wanted shapeProbability (m : ℕ) (t : RankedTreeShape (m + 1) 1) :
    ((randomJoining (m + 1)) {h : RankedHistory (m + 1) | h.rankedTreeShape = t}).toReal =
      (2 : ℝ) ^ (m - t.cherries) / m.factorial

/-- **Weighted generating function by cherries and leaves** (Proposition 2, equation (7)).
Write `u` for the formal square root of `1 - x` by substituting `x = 1 - u²` in the
coefficient polynomials. In the series variable `z`, let `E = exp(2uz)`. The identity
is `F(1-u²,z) ((u-1) E + 1+u) = z (1-u²) (E-1)`. It is an identity in `ℚ[u][[z]]`,
with no choice of analytic branch and no division at the removable singularity `x = 1`. -/
public theorem_wanted weightedSeries_closedForm :
    let u : Polynomial ℚ := Polynomial.X
    let x := 1 - u ^ 2
    let E := PowerSeries.rescale (2 * u) (PowerSeries.exp (Polynomial ℚ))
    let F := PowerSeries.map (Polynomial.compRingHom x) series
    F * (PowerSeries.C (u - 1) * E + PowerSeries.C (1 + u)) =
      PowerSeries.X * PowerSeries.C x * (E - 1)

/-- For more than two leaves the mean cherry count is one third of the leaf size
(Disanto and Wiehe, §3.1.2, p. 11). -/
public theorem_wanted mean_cherries (n : ℕ) (hn : 2 < n) :
    (∑ h : RankedHistory n, (h.cherries : ℚ)) / Fintype.card (RankedHistory n) = (n : ℚ) / 3

/-- For more than six leaves the variance of the cherry count is `2n/45`
(Disanto and Wiehe, §3.1.2, p. 12), centered at its mean `n/3`. -/
public theorem_wanted variance_cherries (n : ℕ) (hn : 6 < n) :
    (∑ h : RankedHistory n, ((h.cherries : ℚ) - (n : ℚ) / 3) ^ 2) /
      Fintype.card (RankedHistory n) = 2 * (n : ℚ) / 45

/-- **Coincidence from the cherry polynomial** (Proposition 1). Averaging the mass
`2^(n-1-o)/(n-1)!` of the first draw's shape over that draw gives the chance that a second
independent draw has the same shape. Equivalently, this evaluates the weighted cherry
polynomial at `1/2`, rather than squaring the masses of its cherry-count classes. -/
public theorem_wanted coincidence_eq_eval (n : ℕ) (hn : 2 ≤ n) :
    coincidence n = (2 : ℚ) ^ (n - 1) / (n - 1).factorial * (pgf n).eval (1 / 2)

end WantedExt.Biology.RankedTreeCherriesWanted
