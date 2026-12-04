/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BulowKlempererRaw
import MathlibExtTest.GameTheory.MechanismDesign.QuantileRankPrice
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal Topology
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (quantileLaw rightSlope)

namespace MathlibExt.GameTheory.MechanismDesign.BulowKlemperer

-- At a tied positive atom the actual second price is the tied value, not zero.
example : (∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin 2 => Measure.dirac (3 : ℝ))) = 3 := by
  have hdir : ∀ᵐ t ∂(Measure.dirac (3 : ℝ)), t ∈ ({3} : Set ℝ) := by
    rw [ae_iff]
    simp
  have htwo := ae_forall_mem (m := 2) (Measure.dirac (3 : ℝ)) hdir
  have he : (fun t : Fin 2 → ℝ => vickreyPrice t) =ᵐ[Measure.pi fun _ : Fin 2 => Measure.dirac (3 : ℝ)]
      (fun _ => 3) := by
    filter_upwards [htwo] with t ht
    have e (j : Fin 2) : t j = 3 := ht j
    rw [← e 0]
    by_cases h : (0 : Fin 2) = vickreyWinner t
    · exact (vickreyPrice_eq_of_forall_le (k := 1) (fun h' => by
        have hn : (0 : Fin 2) ≠ 1 := by decide
        exact hn (h.trans h'.symm)) (fun k _ => by rw [e k,e 1])).trans ((e 1).trans (e 0).symm)
    · exact vickreyPrice_eq_of_forall_le h (fun k _ => by rw [e k,e 0])
  rw [integral_congr_ae he]
  simp

-- No false n=0 side condition: the one-bidder Vickrey price is zero at all reports.
example (b : Fin 1 → ℝ) : vickreyPrice b = 0 := vickreyPrice_fin_one b

private theorem atom_nonneg : Measure.dirac (3 : ℝ) (Set.Iio 0) = 0 := by simp

private theorem atom_fixed_offer_admissible : IsRawAdmissible (Measure.dirac (3 : ℝ)) 1
    (fun _ _ => 1) (fun _ _ => 3) := by
  refine ⟨fun _ => measurable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩,
    fun _ => by simp, fun _ => integrable_const _, fun _ _ _ => integrable_const _, ?_, ?_⟩
  · intro i
    exact ae_of_all _ fun t s _ => by
      simp [SingleParameter.interimAlloc, SingleParameter.interimPayment, SingleParameter.truthfulUtility]
  · intro i
    have hdir : ∀ᵐ t ∂(Measure.dirac (3 : ℝ)), t = 3 := by
      rw [ae_iff]
      simp
    filter_upwards [hdir] with t ht
    simp [ht, SingleParameter.interimAlloc, SingleParameter.interimPayment, SingleParameter.truthfulUtility]

-- With an atom the comparison really can be tight: the legal one-bidder fixed-price
-- mechanism and the second price with two bidders both earn 3.
example : (∫ _ : Fin 1 → ℝ, (3 : ℝ) ∂Measure.pi (fun _ => Measure.dirac (3 : ℝ))) ≤
    ∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin 2 => Measure.dirac (3 : ℝ)) := by
  simpa only [Fin.sum_univ_one] using raw_bulowKlemperer atom_nonneg (isRegular_dirac 3) atom_fixed_offer_admissible

-- The n=0 branch really applies to the empty mechanism and compares to the actual
-- price of a one-bidder Vickrey auction.
example : (∫ (_t : Fin 0 → ℝ), ∑ _i : Fin 0, (0 : ℝ)
    ∂Measure.pi (fun _ => Measure.dirac (3 : ℝ))) ≤
      ∫ (t : Fin 1 → ℝ), vickreyPrice t ∂Measure.pi (fun _ => Measure.dirac (3 : ℝ)) := by
  classical
  have h : IsRawAdmissible (Measure.dirac (3 : ℝ)) 0 (fun _ _ => 0) (fun _ _ => 0) :=
    ⟨fun i => Fin.elim0 i, fun _ i => Fin.elim0 i, fun _ => by simp,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  exact raw_bulowKlemperer atom_nonneg (isRegular_dirac 3) h

open RawBKTest in
private noncomputable def offerTwoAlloc (t : Fin 1 → ℝ) (i : Fin 1) : ℝ :=
  if 2 ≤ t i then 1 else 0

private noncomputable def offerTwoPay (t : Fin 1 → ℝ) (i : Fin 1) : ℝ :=
  if 2 ≤ t i then 2 else 0

open RawBKTest SingleParameter in
private theorem pareto_offerTwo_admissible : IsRawAdmissible pareto 1 offerTwoAlloc offerTwoPay := by
  have hm (i : Fin 1) : MeasurableSet {t : Fin 1 → ℝ | (2 : ℝ) ≤ t i} :=
    measurableSet_le measurable_const (measurable_pi_apply i)
  have hQ (i : Fin 1) (s : ℝ) :
      interimAlloc (Measure.pi fun _ : Fin 1 => pareto) offerTwoAlloc i s =
        if 2 ≤ s then 1 else 0 := by
    simp [interimAlloc, offerTwoAlloc]
  have hP (i : Fin 1) (s : ℝ) :
      interimPayment (Measure.pi fun _ : Fin 1 => pareto) offerTwoPay i s =
        if 2 ≤ s then 2 else 0 := by
    simp [interimPayment, offerTwoPay]
  refine ⟨fun i => Measurable.ite (hm i) measurable_const measurable_const, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t i
    unfold offerTwoAlloc
    split_ifs <;> simp [Set.mem_Icc]
  · intro t
    rw [Fin.sum_univ_one]
    unfold offerTwoAlloc
    split_ifs <;> simp
  · intro i
    have he : (fun t => offerTwoPay t i) = {t : Fin 1 → ℝ | (2 : ℝ) ≤ t i}.indicator
        (fun _ => (2 : ℝ)) := by
      funext t
      by_cases h : (2 : ℝ) ≤ t i <;> simp [offerTwoPay, Set.indicator, h]
    rw [he]
    exact (integrable_const _).indicator (hm i)
  · intro i s _
    simpa only [offerTwoPay, Function.update_self] using
      (integrable_const (if (2 : ℝ) ≤ s then (2 : ℝ) else 0) :
        Integrable _ (Measure.pi fun _ : Fin 1 => pareto))
  · intro i
    exact ae_of_all _ fun t s _ => by
      unfold truthfulUtility
      rw [hQ, hQ, hP, hP]
      split_ifs <;> linarith
  · intro i
    exact ae_of_all _ fun t => by
      unfold truthfulUtility
      rw [hQ, hP]
      split_ifs <;> linarith

open RawBKTest in
private theorem pareto_offerTwo_revenue :
    (∫ t, ∑ i, offerTwoPay t i ∂Measure.pi (fun _ : Fin 1 => pareto)) = 1 := by
  rw [show (fun t => ∑ i, offerTwoPay t i) = (fun t => offerTwoPay t 0) from
    funext fun _ => Fin.sum_univ_one _]
  have he : (fun t : Fin 1 → ℝ => offerTwoPay t 0) =
      (fun v : ℝ => (Set.Ici (2 : ℝ)).indicator (fun _ => (2 : ℝ)) v) ∘
        (Function.eval (0 : Fin 1)) := by
    funext t
    by_cases h : (2 : ℝ) ≤ t 0 <;> simp [offerTwoPay, Set.indicator, h]
  rw [he]
  let g := (Set.Ici (2 : ℝ)).indicator (fun _ => (2 : ℝ))
  have hm := (measurePreserving_eval (fun _ : Fin 1 => pareto) 0).map_eq
  have hg : Measurable g := measurable_const.indicator measurableSet_Ici
  change (∫ t, g (Function.eval (0 : Fin 1) t) ∂Measure.pi (fun _ => pareto)) = _
  rw [← integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable hg.aestronglyMeasurable,
    hm, integral_indicator_const _ measurableSet_Ici]
  change acceptProb pareto 2 • (2 : ℝ) = 1
  rw [pareto_accept (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num [smul_eq_mul]

open RawBKTest in
-- The one-bidder posted price 2 earns 1 under the infinite-mean equal-revenue law.
-- The comparison itself comes from BK, not comparison of the two numerals.
private theorem pareto_offerTwo_bk :
    ¬ Integrable (fun x : ℝ => x) pareto ∧
    (∫ t, ∑ i, offerTwoPay t i ∂Measure.pi (fun _ : Fin 1 => pareto)) = 1 ∧
    (∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin 2 => pareto)) = 2 ∧
    (∫ t, ∑ i, offerTwoPay t i ∂Measure.pi (fun _ : Fin 1 => pareto)) ≤
      (∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin 2 => pareto)) :=
  ⟨pareto_not_integrable, pareto_offerTwo_revenue, pareto_two_vickrey,
    raw_bulowKlemperer pareto_nonneg pareto_regular pareto_offerTwo_admissible⟩

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.RawBKClients.0.MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.pareto_offerTwo_bk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pareto_offerTwo_bk

/--
info: 'MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.raw_bulowKlemperer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms raw_bulowKlemperer

end MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
