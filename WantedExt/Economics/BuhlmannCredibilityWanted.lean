/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped Topology

namespace WantedExt.Economics

/-- For fixed between-group variance `a > 0` and expected within-group variance `v ≥ 0`,
the Bühlmann credibility factor `n * a / (n * a + v)` tends to `1` as the observation
count tends to infinity. Independently, if `a = 0` and `v > 0`, the factor is `0` for
every natural observation count.

The limit is indexed by all natural numbers; the extra term at zero does not affect
convergence and agrees with restricting observation counts to `n ≥ 1`.

Source for the coefficient: *Bühlmann Model*, ACT 4630, University of Manitoba,
Winter 2017. The limit and zero-variance refinement follow from that coefficient formula.
https://home.cc.umanitoba.ca/~farhadi/ACT4630Winter2017/Buhlmann.pdf -/
public theorem_wanted buhlmannCredibility_limit (a v : ℝ) :
    (0 < a → 0 ≤ v →
      Tendsto (fun n : ℕ => (n : ℝ) * a / ((n : ℝ) * a + v)) atTop (𝓝 1)) ∧
    (a = 0 → 0 < v → ∀ n : ℕ, (n : ℝ) * a / ((n : ℝ) * a + v) = 0)

end WantedExt.Economics
