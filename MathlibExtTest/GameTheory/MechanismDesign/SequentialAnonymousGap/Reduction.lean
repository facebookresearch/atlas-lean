/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Reduction

/-! # From regular buyers to triangular lists: client checks

End to end: any regular environment, order and prices yield a triangular list with the same
value of the revenue formula `seqRevenue` and a pointwise smaller anonymous revenue; ordering
and the reduction of the deterministic unit act on such lists. -/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

namespace MathlibExtTest.SequentialAnonymousGap.Reduction

/-- Lemma 2 for an arbitrary regular environment: same value of the revenue formula, smaller
anonymous revenue at every nonnegative price, valid triangular parameters. -/
example {ι : Type} [Fintype ι] (μ : ι → Measure ℝ) (hμ : ∀ i, IsRegularLaw (μ i))
    (order : List ι) (hnd : order.Nodup) (price : ι → ℝ) (hp : ∀ i, 0 ≤ price i) :
    seqRevenue μ order price = seqRevenueList (toTri μ order price) ∧
      Valid (toTri μ order price) ∧
      ∀ x, 0 ≤ x → triAP (toTri μ order price) x ≤ anonymousRevenue μ x :=
  ⟨seqRevenue_eq_toTri μ order price, valid_toTri (fun i => (hμ i).toIsValueLaw) order hp,
    fun _ hx => triAP_toTri_le hμ hnd hp hx⟩

-- Lemma 1 (ordering): visiting the higher value first gains `1/2` here.
example : seqRevenueList [(1, 1 / 2), (3, 1 / 2)] = 5 / 4 := by norm_num [seqRevenueList]
example : seqRevenueList [(3, 1 / 2), (1, 1 / 2)] = 7 / 4 := by norm_num [seqRevenueList]
example : seqRevenueList [(1, 1 / 2), (3, 1 / 2)] ≤
    seqRevenueList ([(1, 1 / 2), (3, 1 / 2)].insertionSort GeFst) :=
  seqRevenueList_le_insertionSort fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> norm_num

-- The deterministic-unit step on a concrete list.
example : seqRevenueList [(3, 1 / 2), (1, 1 / 2)] ≤
    1 + excess ([(3, 1 / 2), (1, 1 / 2)].filter Keep) := by
  refine seqRevenueList_le_one_add_excess fun a ha => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> norm_num

-- Triangular dominance at the price `v` itself is exact (buying at equality).
example (μ : Measure ℝ) (h : IsRegularLaw μ) (v : ℝ) (hv : 0 < v) :
    refuseProb μ v ≤ 1 - acceptProb μ v := by
  have := h.refuseProb_le_triRefuse hv.le v
  rwa [triRefuse_self hv] at this

end MathlibExtTest.SequentialAnonymousGap.Reduction
