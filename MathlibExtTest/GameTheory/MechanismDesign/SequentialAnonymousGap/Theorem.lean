/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Theorem

/-! # The upper bound `SPM ≤ C* · AP`: client checks

End to end on a concrete triangular list (one buyer with the deterministic value `1`, whose
anonymous revenue is at most `1`) and for arbitrary regular environments. -/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

namespace MathlibExtTest.SequentialAnonymousGap.Theorem

example : seqRevenueList [((1 : ℝ), (1 : ℝ))] ≤ cStar := by
  refine triangular_seqRevenue_le (fun a ha => ?_) fun x hx => ?_
  · simp only [List.mem_singleton] at ha; subst ha; norm_num
  · unfold triAP triProd
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rcases le_or_gt x 1 with h | h
    · rw [triRefuse_of_le hx h]; norm_num; linarith
    · rw [triRefuse_of_lt zero_le_one h]; norm_num

example {ι : Type} [Fintype ι] (μ : ι → Measure ℝ) (hμ : ∀ i, IsRegularLaw (μ i))
    (order : List ι) (hnd : order.Nodup) (price : ι → ℝ) (hp : ∀ i, 0 ≤ price i) (A : ℝ)
    (hA : 0 ≤ A) (hAP : ∀ x, 0 ≤ x → anonymousRevenue μ x ≤ A) :
    seqRevenue μ order price ≤ cStar * A :=
  seqRevenue_le_sharpConstant_mul hμ hnd hp hA hAP

example : (2 : ℝ) ≤ cStar := two_le_sharpConstant

end MathlibExtTest.SequentialAnonymousGap.Theorem
