/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ProcessBalances.ScalarRecyclePurgeBypass

/-! # Steady throughput of a rework loop -/

namespace WantedExt.Chemistry

/-- **Steady throughput of a rework loop.** An operation receives fresh feed `f ≥ 0`
and splits its output into disjoint good, scrap and rework fractions `g, s, r ≥ 0`
with `g + s + r = 1`, returning the rework to its input. The good and scrap flows
at throughput `x` are `g * x` and `s * x`.

If `r < 1`, the steady balance `x = f + r * x` has the unique solution
`x = f / (1 - r)`. At steady throughput, good and scrap flows sum to `f`.
If `r = 1` and `f > 0`, there is no steady throughput; if `r = 1` and `f = 0`,
every real throughput is steady. Choosing the fractions optimally is outside this result.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
second edition, seventh paperback printing (November 2026), Nob Hill Publishing,
Section 4.3, Eq. 4.36, printed p. 127,
https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/.
The cited equation gives the species balance with accumulation, flows and production;
the rework formulas here are its steady, conserved-flow specialization. -/
public theorem_wanted steady_throughput_rework_loop (f g s r : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hpartition : g + s + r = 1) :
    let good (x : ℝ) := g * x
    let scrap (x : ℝ) := s * x
    (r < 1 → ∀ x : ℝ, x = f + r * x ↔ x = f / (1 - r)) ∧
    (∀ x : ℝ, x = f + r * x → good x + scrap x = f) ∧
    (r = 1 → 0 < f → ¬ ∃ x : ℝ, x = f + r * x) ∧
    (r = 1 → f = 0 → ∀ x : ℝ, x = f + r * x)

end WantedExt.Chemistry
