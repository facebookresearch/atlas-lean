/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.PaymentCurve
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Mechanism
import Mathlib.Tactic.NormNum

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open RevenueCurveLaw SharpAnonymousPricing

namespace SharpOptTest.PaymentCurve

noncomputable section

private abbrev law := valueLaw (fun _ : ℝ => (1 : ℝ))
private abbrev μ (_ : Fin 1) := law
private abbrev offer (_ : Fin 1) : ℝ := 1

private theorem shape : IsRegular law ∧ ∀ q ∈ Icc (0 : ℝ) 1, revenueCurve law q = 1 :=
  isRegular_valueLaw (concaveOn_const 1 (convex_Icc 0 1)) continuousOn_const zero_le_one zero_le_one

private theorem sells : law.real (Ici 1) = 1 := by
  rw [valueLaw_real_Ici (concaveOn_const 1 (convex_Icc 0 1)) continuousOn_const zero_le_one]
  apply le_antisymm (sellQuantile_mem continuousOn_const zero_le_one 1).1.2
  apply le_csSup (bddAbove_sellSet 1)
  exact ⟨⟨zero_le_one, le_rfl⟩, by norm_num⟩

private theorem payment : (spm offer).revenue μ = 1 := by
  rw [spm_revenue, Fin.sum_univ_one, Fin.prod_univ_one]
  simpa [spmSet, offer] using sells

private theorem tail_zero {x : ℝ} (hx : 0 < x) : (virtualLaw (revenueCurve law)).real (Ici x) = 0 := by
  rw [virtualLaw_real_Ici shape.1.2.2.2, virtualQuantile_congr shape.2]
  refine le_antisymm (csSup_le (insert_nonempty _ _) ?_) (virtualQuantile_nonneg x)
  rintro w (rfl | ⟨hw, hs⟩)
  · exact le_rfl
  · have he : rightSlope (fun _ : ℝ => (1 : ℝ)) w = 0 := by
      exact (hasDerivWithinAt_const w (Ioi w) (1 : ℝ)).derivWithin (uniqueDiffWithinAt_Ioi w)
    rw [he] at hs
    exact (not_le.mpr hx hs).elim

private theorem no_tail : (∫ x in Ioi (0 : ℝ),
    (1 - ∏ i, (1 - (virtualLaw (revenueCurve (μ i))).real (Ici x)))) = 0 := by
  calc
    _ = ∫ x in Ioi (0 : ℝ), (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change 1 - (∏ i : Fin 1, (1 - (virtualLaw (revenueCurve (μ i))).real (Ici x))) = 0
      rw [Fin.prod_univ_one, show (virtualLaw (revenueCurve (μ 0))).real (Ici x) = 0 from tail_zero hx]
      ring
    _ = 0 := by simp

/-- Price one sells to this equal-revenue buyer with certainty. The entire unit of revenue
is accounted for by the endpoint; using only the positive virtual-surplus integral fails. -/
example : (spm offer).revenue μ = 1 ∧
    (spm offer).revenue μ ≤ (∑ i, revenueCurve (μ i) 0) + ∫ x in Ioi (0 : ℝ),
      (1 - ∏ i, (1 - (virtualLaw (revenueCurve (μ i))).real (Ici x))) := by
  refine ⟨payment, ?_⟩
  exact revenue_le_extended_virtual_surplus μ (fun _ => shape.1) (spm offer)
    (spm_isBayesOptimalCandidate μ offer) (measurable_spm_alloc offer)

example : ¬ ((spm offer).revenue μ ≤ ∫ x in Ioi (0 : ℝ),
    (1 - ∏ i, (1 - (virtualLaw (revenueCurve (μ i))).real (Ici x)))) := by
  rw [payment, no_tail]
  norm_num

example : SingleItemPricing.revenueCurve law 0 = 0 ∧ revenueCurve law 0 = 1 :=
  ⟨by simp [SingleItemPricing.revenueCurve], shape.2 0 ⟨le_rfl, zero_le_one⟩⟩

#print axioms revenue_le_extended_virtual_surplus
#print axioms raw_limit_eq_extended
#print axioms raw_virtualLaw_eq

end

end SharpOptTest.PaymentCurve
