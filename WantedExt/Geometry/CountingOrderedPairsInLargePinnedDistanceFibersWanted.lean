/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Geometry.Metric

@[expose] public section

namespace MathlibExt.Geometry.CountingOrderedPairsInLargePinnedDistanceFibersWanted

open scoped Finset

open Classical in
/-- **Sum formula for ordered pairs in large pinned-distance fibers, as a statement.**
For a finite point set `P` in a
metric space and any natural threshold `t`, the number of ordered pairs `(x, y)` of distinct
points of `P` whose distance from the pin `x` has a fiber of size at least `t` equals the sum,
over pins and distinct attained distances with fibers of size at least `t`, of those fiber sizes.
Each fiber excludes its pin. The attained distances use the erase/image representation of
`distinctDistancesFrom`.

Sources:
* [Mathlib, `Finset.card_eq_sum_card_image`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L1017-L1023).
* [Atlas, `distinctDistancesFrom`](https://github.com/facebookresearch/atlas-lean/blob/4c0f3fec8fbe595391443944eb3a072f798dca33/MathlibExt/Geometry/Metric.lean#L71-L75).
-/
public theorem_wanted orderedPairsInLargePinnedDistanceFibers_card_eq_sum
    {X : Type*} [MetricSpace X] (P : Finset X) (t : ℕ) :
    let F := fun (x : X) (r : ℝ) => (P.erase x).filter fun y => dist y x = r
    #(P.offDiag.filter fun pair => t ≤ (F pair.1 (dist pair.2 pair.1)).card) =
      ∑ x ∈ P,
        ∑ r ∈ ((P.erase x).image fun y => dist y x).filter (fun r => t ≤ (F x r).card),
          (F x r).card

end MathlibExt.Geometry.CountingOrderedPairsInLargePinnedDistanceFibersWanted
