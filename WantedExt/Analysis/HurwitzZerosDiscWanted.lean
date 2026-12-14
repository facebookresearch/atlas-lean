/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Hurwitz's theorem on zeros in a disc

A locally uniform limit of holomorphic functions preserves zero counts on a disc whose
boundary circle carries no zero of the limit: past some index, each approximant has the same
number of zeros in the open disc as the limit, counted with multiplicity.
-/

public section

namespace WantedExt.Analysis.HurwitzZerosDiscWanted

open Filter

/-- **Hurwitz's theorem on zeros in a disc.** Let $U \subseteq \mathbb{C}$ be open and let
$F_n : U \to \mathbb{C}$ be holomorphic functions converging to $f$ uniformly on every compact
subset of $U$. Fix $a \in \mathbb{C}$ and $r > 0$ with $\{z : |z - a| \le r\} \subseteq U$.
If $f$ is nonzero everywhere on $|z - a| = r$, then there is $N \ge 1$ such that for each
$n \ge N$, the zero counts of $F_n$ and $f$ in $|z - a| < r$ agree, counting each zero with
its multiplicity. The counts are the finsums of the divisors on the open disc, which for
holomorphic functions count zeros with multiplicity.

Source: Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10 (November 5, 2026),
§5.4.3, Theorem 5.4.6, p. 142, specialized to a positively oriented circle; the disc formulation
is discussed on p. 143 (https://www.jirka.org/ca/ca.pdf#page=142). -/
theorem_wanted hurwitz_zeros_disc
    {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hlim : TendstoLocallyUniformlyOn F f atTop U)
    {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall a r ⊆ U)
    (hf0 : ∀ z ∈ Metric.sphere a r, f z ≠ 0) :
    ∃ N ≥ 1, ∀ n ≥ N,
      ∑ᶠ z, MeromorphicOn.divisor (F n) (Metric.ball a r) z =
      ∑ᶠ z, MeromorphicOn.divisor f (Metric.ball a r) z

end WantedExt.Analysis.HurwitzZerosDiscWanted
