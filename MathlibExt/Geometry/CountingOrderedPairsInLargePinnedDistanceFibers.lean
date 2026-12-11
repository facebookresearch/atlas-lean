/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting ordered pairs in large pinned-distance fibers

For a finite set in a metric space and a natural threshold, the number of ordered distinct
pairs whose pinned-distance fiber meets the threshold equals the sum of the sizes of the
qualifying fibers. The proof counts pairs by their pins and then by their attained distances.

Sources:
* [Mathlib, `Finset.card_eq_sum_card_image`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L1017-L1023).
* [Atlas, `distinctDistancesFrom`](https://github.com/facebookresearch/atlas-lean/blob/4c0f3fec8fbe595391443944eb3a072f798dca33/MathlibExt/Geometry/Metric.lean#L71-L75).
-/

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
public theorem orderedPairsInLargePinnedDistanceFibers_card_eq_sum
    {X : Type*} [MetricSpace X] (P : Finset X) (t : ℕ) :
    let F := fun (x : X) (r : ℝ) => (P.erase x).filter fun y => dist y x = r
    #(P.offDiag.filter fun pair => t ≤ (F pair.1 (dist pair.2 pair.1)).card) =
      ∑ x ∈ P,
        ∑ r ∈ ((P.erase x).image fun y => dist y x).filter (fun r => t ≤ (F x r).card),
          (F x r).card
    := by
  dsimp only
  let F := fun (x : X) (r : ℝ) => (P.erase x).filter fun y => dist y x = r
  let S := P.offDiag.filter fun pair => t ≤ (F pair.1 (dist pair.2 pair.1)).card
  change S.card = ∑ x ∈ P, ∑ r ∈ ((P.erase x).image fun y => dist y x).filter
    (fun r => t ≤ (F x r).card), (F x r).card
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := P) (by
    intro pair hpair
    exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpair).1).1)]
  apply Finset.sum_congr rfl
  intro x hx
  calc
    (S.filter fun pair => pair.1 = x).card =
        ((P.erase x).filter fun y => t ≤ (F x (dist y x)).card).card := by
      apply Finset.card_bij (fun pair _ => pair.2)
      · intro pair hpair
        rcases Finset.mem_filter.mp hpair with ⟨hpair, hpin⟩
        rcases Finset.mem_filter.mp hpair with ⟨hpair, hlarge⟩
        rcases Finset.mem_offDiag.mp hpair with ⟨_, hy, hne⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by
          simpa only [hpin] using hne.symm, hy⟩, by simpa only [hpin] using hlarge⟩
      · intro pair hpair other hother heq
        exact Prod.ext ((Finset.mem_filter.mp hpair).2.trans
          (Finset.mem_filter.mp hother).2.symm) heq
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hy, hlarge⟩
        rcases Finset.mem_erase.mp hy with ⟨hne, hy⟩
        exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨hx, hy, hne.symm⟩, hlarge⟩, rfl⟩, rfl⟩
    _ = _ := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      congr 1
      apply Finset.filter_congr
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_image_of_mem (fun y => dist y x) hy,
        true_and]

end MathlibExt.Geometry.CountingOrderedPairsInLargePinnedDistanceFibersWanted
