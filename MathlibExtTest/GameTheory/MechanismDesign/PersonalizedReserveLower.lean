/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveLower
import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw
import MathlibExt.GameTheory.MechanismDesign.UniformTwoReserve
import all MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound
import Mathlib.Tactic.FinCases

/-! # Client for the eager lower virtual-revenue inequality

Two bidders with the equal-revenue law (the law of `1 / U`; infinite mean). Its raw revenue
curve is identically `1` on `(0, 1]`, so the virtual value `rightSlope` vanishes on `(0, 1)` and
the whole virtual revenue sits in the term `limitAtZero = 1` at quantile `0`. With reserves `1`
(the bottom of the support) the lower inequality gives each bidder an expected payment of at
least `1`, which shows that the `limitAtZero` term is not vacuous. Only this lower bound is
proved here: the client neither computes the expected payment nor claims that every profile pays
`1`. For this law the limit is attained: every posted price `p ≥ 1` earns exactly
`limitAtZero = 1`, and the endpoint identity `revenueCurve 1 = limitAtZero + ∫_0^1 rightSlope`
is `1 = 1 + 0`.

The other blocks test the hypotheses and conventions of the pages: a negative reserve (bidder
`0`'s `bigBid` loses and a winning bid pays more than its threshold), a measure of mass `2` on
one bidder's bid (winning mass `2`, payment integral `2`), the inclusive and strict tails at a
triangular law's top atom, and the quantile form for independent triangular bidders.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)

namespace MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveLower

/-! ### The equal-revenue law

The law of `1 / U` is the fixture `VirtualRevenueBound.pareto` of the `VirtualRevenueBound`
tests; the facts below are its existing lemmas under this client's names. -/

open MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound in
/-- The law of `1 / U`, `U` uniform on `(0, 1]`. -/
noncomputable def equalRevenue : Measure ℝ := pareto

open MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound

theorem measurable_one_div : Measurable fun u : ℝ => 1 / u := measurable_inv'

theorem equalRevenue_apply {s : Set ℝ} (hs : MeasurableSet s) :
    equalRevenue s = volume ((fun u : ℝ => 1 / u) ⁻¹' s ∩ Ioc 0 1) :=
  pareto_apply hs

instance : IsProbabilityMeasure equalRevenue := inferInstanceAs (IsProbabilityMeasure pareto)

theorem equalRevenue_Iio_zero : equalRevenue (Iio 0) = 0 := pareto_Iio_zero

theorem acceptProb_equalRevenue (p : ℝ) :
    acceptProb equalRevenue p = if p ≤ 1 then 1 else 1 / p := by
  split_ifs with hp
  · exact acceptProb_pareto_of_le hp
  · exact acceptProb_pareto (not_le.mp hp).le

theorem quantilePrice_equalRevenue {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    quantilePrice equalRevenue q = 1 / q :=
  quantilePrice_pareto ⟨hq0, hq1⟩

/-- The equal-revenue law is regular: its raw revenue curve is `1` on `(0, 1]`. -/
theorem isRegular_equalRevenue : IsRegular equalRevenue := isRegular_pareto

theorem revenueCurve_equalRevenue {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    revenueCurve equalRevenue q = 1 :=
  revenueCurve_pareto hq

theorem rightSlope_equalRevenue {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    rightSlope (revenueCurve equalRevenue) q = 0 :=
  rightSlope_pareto hq

theorem integral_rightSlope_equalRevenue {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ q in (0 : ℝ)..s, rightSlope (revenueCurve equalRevenue) q = 0 := by
  have hne : ∀ᵐ q ∂(volume : Measure ℝ), q ≠ 1 := by
    rw [ae_iff]
    simp
  have h : ∫ q in (0 : ℝ)..s, rightSlope (revenueCurve equalRevenue) q =
      ∫ _ in (0 : ℝ)..s, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with q hq hmem
    rw [uIoc_of_le hs.1] at hmem
    exact rightSlope_equalRevenue ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans hs.2) hq⟩
  rw [h, intervalIntegral.integral_zero]

theorem limitAtZero_equalRevenue : limitAtZero (revenueCurve equalRevenue) = 1 :=
  limitAtZero_pareto

theorem quantilePrice_equalRevenue_one : quantilePrice equalRevenue 1 = 1 := by
  rw [quantilePrice_equalRevenue one_pos le_rfl, div_one]

/-- **The endpoint limit is attained for the equal-revenue law.** Every posted price `p ≥ 1`
earns exactly the limiting revenue `limitAtZero = 1` at quantile `0+`. -/
example : limitAtZero (revenueCurve equalRevenue) = 1 ∧
    ∀ p : ℝ, 1 ≤ p → p * acceptProb equalRevenue p = limitAtZero (revenueCurve equalRevenue) := by
  refine ⟨limitAtZero_equalRevenue, fun p hp => ?_⟩
  rw [limitAtZero_equalRevenue, acceptProb_equalRevenue]
  split_ifs with h
  · rw [mul_one]; exact le_antisymm h hp
  · exact mul_one_div_cancel (ne_of_gt (lt_of_lt_of_le one_pos hp))

private noncomputable abbrev ν2 : Fin 2 → Measure ℝ := fun _ => equalRevenue

/-- **Each equal-revenue bidder pays at least `1` in expectation** under reserves `1`, entirely
through the virtual revenue at quantile `0`. -/
theorem one_le_integral_eagerReserve_pay (i : Fin 2) :
    1 ≤ ∫ t, (eagerReserve 2 (fun _ => 1)).pay t i ∂(Measure.pi ν2) := by
  have hr : (0 : Fin 2 → ℝ) ≤ fun _ => 1 := fun _ => zero_le_one
  have h := integral_eagerReserve_pay_ge hr ν2 (i := i) equalRevenue_Iio_zero
    isRegular_equalRevenue (by rw [quantilePrice_equalRevenue_one])
    (integrable_eagerReserve_pay_of_isRegular ν2 (fun _ => equalRevenue_Iio_zero)
      (fun _ => isRegular_equalRevenue) hr i)
  have hzero : ∀ b : Fin 2 → ℝ, ∫ q in (0 : ℝ)..winProb ν2 (fun _ => 1) b i,
      rightSlope (revenueCurve (ν2 i)) q = 0 := fun b =>
    integral_rightSlope_equalRevenue ⟨measureReal_nonneg, measureReal_le_one⟩
  simp only [hzero, integral_zero, add_zero] at h
  rwa [limitAtZero_equalRevenue] at h

/-! ### Triangular laws (an atom at the top value) -/

/-- The bottom of a triangular law's support is below its top value. -/
theorem quantilePrice_triLaw_one_le (θ : TriParam) : quantilePrice (triLaw θ) 1 ≤ θ.v := by
  refine quantilePrice_le_of_acceptProb_lt (triLaw_Iio_zero θ) le_rfl ?_
  rw [acceptProb_triLaw, ite_eq_right (lt_irrefl _), max_eq_left θ.v_pos.le,
    div_lt_one (by linarith [θ.v_pos, θ.r_pos])]
  linarith [θ.v_pos]

/-- **Atomic client.** For independent triangular bidders (each with an atom at its top value)
and reserves at the top values, every hypothesis of the quantile-form lower inequality holds, so
each bidder's expected payment dominates its quantile virtual revenue. -/
example (θ : Fin 3 → TriParam) (i : Fin 3) :
    limitAtZero (revenueCurve (triLaw (θ i))) +
        ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve (triLaw (θ i))) q *
          SingleParameter.interimAlloc (Measure.pi fun j => triLaw (θ j))
            (eagerReserve 3 fun j => (θ j).v).alloc i (quantilePrice (triLaw (θ i)) q) ≤
      ∫ t, (eagerReserve 3 fun j => (θ j).v).pay t i ∂(Measure.pi fun j => triLaw (θ j)) := by
  have hr : (0 : Fin 3 → ℝ) ≤ fun j => (θ j).v := fun j => (θ j).v_pos.le
  exact integral_eagerReserve_pay_ge_quantile hr (fun j => triLaw (θ j)) (triLaw_Iio_zero _)
    (isRegular_triLaw _) (quantilePrice_triLaw_one_le _)
    (integrable_eagerReserve_pay_of_isRegular _ (fun j => triLaw_Iio_zero _)
      (fun j => isRegular_triLaw _) hr i)

/-! ### A negative own reserve

With reserves `(-10, 0)` and bids `(0, 1)`, bidder `0`'s `bigBid` is `-8` and loses, its
threshold is `0`, and its bid `2` wins and pays `1`. The winning-bid and price interpretations
can therefore fail when bidder `0`'s own reserve is negative. -/

private theorem filteredBid_neg (z : ℝ) :
    filteredBid ![-10, 0] (Function.update ![0, 1] 0 z) =
      ![if -10 ≤ z then z else -1, 1] := by
  funext j
  fin_cases j <;> simp [filteredBid]

example :
    bigBid ![-10, 0] ![0, 1] 0 = -8 ∧ bigBid ![-10, 0] ![0, 1] 0 ∉ winSet ![-10, 0] ![0, 1] 0 ∧
      eagerThreshold ![-10, 0] ![0, 1] 0 = 0 ∧ (2 : ℝ) ∈ winSet ![-10, 0] ![0, 1] 0 ∧
      eagerPrice ![-10, 0] (Function.update ![0, 1] 0 2) = 1 := by
  have hbig : bigBid ![-10, 0] ![0, 1] 0 = -8 := by
    simp [bigBid, Fin.sum_univ_two]
    norm_num
  refine ⟨hbig, ?_, ?_, ?_, ?_⟩
  · rw [hbig]
    rintro ⟨-, hw⟩
    norm_num [eagerWinner, filteredBid_neg, vickreyWinner_finTwo] at hw
  · rw [eagerThreshold, hbig]
    norm_num [eagerPrice, eagerWinner, filteredBid_neg, vickreyWinner_finTwo, vickreyPrice_finTwo]
  · refine ⟨⟨0, by norm_num⟩, ?_⟩
    norm_num [eagerWinner, filteredBid_neg, vickreyWinner_finTwo]
  · norm_num [eagerPrice, eagerWinner, filteredBid_neg, vickreyWinner_finTwo, vickreyPrice_finTwo]

-- Swapping the reserves makes the rival's reserve negative while the bidder's own reserve is
-- zero. This time the high bid wins and pays the threshold of one.
example : bigBid ![0, -10] ![0, 1] 0 = 2 ∧ (2 : ℝ) ∈ winSet ![0, -10] ![0, 1] 0 ∧
    eagerThreshold ![0, -10] ![0, 1] 0 = 1 := by
  have hb : bigBid ![0, -10] ![0, 1] 0 = 2 := by
    norm_num [bigBid, Fin.sum_univ_two]
  have hf : filteredBid ![0, -10] (Function.update ![0, 1] 0 2) = ![2, 1] := by
    funext j
    fin_cases j
    · change filteredBid ![0, -10] (Function.update ![0, 1] 0 2) (0 : Fin 2) = 2
      norm_num [filteredBid]
    · change filteredBid ![0, -10] (Function.update ![0, 1] 0 2) (1 : Fin 2) = 1
      norm_num [filteredBid, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  refine ⟨hb, ⟨⟨0, by norm_num⟩, ?_⟩, ?_⟩
  · norm_num [eagerWinner, hf, vickreyWinner_finTwo]
  · rw [eagerThreshold, hb]
    norm_num [eagerPrice, eagerWinner, hf, vickreyWinner_finTwo, vickreyPrice_finTwo]

/-! ### A finite measure that is not a probability

One bidder with reserve `1` and the measure `δ₂ + δ₂` of total mass `2` on its bid: the
winning set has mass `2`, and the payment integral is `2`, the threshold `1` times that mass. -/

private theorem winSet_one : winSet (fun _ : Fin 1 => (1 : ℝ)) 0 0 = Ici 1 := by
  ext z
  change Wins _ (Function.update 0 0 z) 0 ↔ 1 ≤ z
  constructor
  · rintro ⟨⟨j, hj⟩, -⟩
    simpa [Fin.eq_zero j] using hj
  · intro hz
    exact ⟨⟨0, by simpa using hz⟩, Subsingleton.elim _ _⟩

example :
    (Measure.dirac (2 : ℝ) + Measure.dirac 2).real (winSet (fun _ : Fin 1 => (1 : ℝ)) 0 0) = 2 ∧
      ∫ z, (eagerReserve 1 fun _ => (1 : ℝ)).pay (Function.update 0 0 z) 0
        ∂(Measure.dirac (2 : ℝ) + Measure.dirac 2) = 2 := by
  have hr : (0 : Fin 1 → ℝ) ≤ fun _ => 1 := fun _ => zero_le_one
  have hmass : (Measure.dirac (2 : ℝ) + Measure.dirac 2).real
      (winSet (fun _ : Fin 1 => (1 : ℝ)) 0 0) = 2 := by
    rw [winSet_one, measureReal_def, add_apply, Measure.dirac_apply' _ measurableSet_Ici]
    norm_num [Set.indicator]
  have hτ : eagerThreshold (fun _ : Fin 1 => (1 : ℝ)) 0 0 = 1 := by
    rw [eagerThreshold, eagerPrice]
    refine max_eq_left (vickreyPrice_le_of_forall zero_le_one fun j hj => ?_)
    exact absurd (Subsingleton.elim j _) hj
  refine ⟨hmass, ?_⟩
  rw [integral_eagerReserve_pay_update hr, hτ, hmass, one_mul]

/-! ### Inclusive and strict tails at an atom

At the top value `v` of a triangular law, an atom, the inclusive tail `[v, ∞)` has the atom mass
`r / (v + r) > 0`, while the strict tail `(v, ∞)` has mass `0`. Both threshold bounds apply, with
different winning masses. -/

example (θ : TriParam) :
    0 < acceptProb (triLaw θ) θ.v ∧ (triLaw θ).real (Ioi θ.v) = 0 ∧
      limitAtZero (revenueCurve (triLaw θ)) +
          ∫ q in (0 : ℝ)..acceptProb (triLaw θ) θ.v, rightSlope (revenueCurve (triLaw θ)) q ≤
        θ.v * acceptProb (triLaw θ) θ.v ∧
      limitAtZero (revenueCurve (triLaw θ)) +
          ∫ q in (0 : ℝ)..(triLaw θ).real (Ioi θ.v), rightSlope (revenueCurve (triLaw θ)) q ≤
        θ.v * (triLaw θ).real (Ioi θ.v) := by
  refine ⟨?_, ?_, limitAtZero_add_integral_le_mul_acceptProb (triLaw_Iio_zero θ)
    (isRegular_triLaw θ) (quantilePrice_triLaw_one_le θ),
    limitAtZero_add_integral_le_mul_Ioi (triLaw_Iio_zero θ) (isRegular_triLaw θ)
      (quantilePrice_triLaw_one_le θ)⟩
  · rw [acceptProb_triLaw, ite_eq_right (lt_irrefl _), max_eq_left θ.v_pos.le]
    exact div_pos θ.r_pos (by linarith [θ.v_pos, θ.r_pos])
  · rw [← compl_Iic, measureReal_compl measurableSet_Iic]
    simp only [measureReal_def]
    rw [triLaw_Iic_toReal θ θ.v_pos, ite_eq_right (lt_irrefl _), measure_univ]
    norm_num

/-! ### The endpoint identity for the equal-revenue law

`revenueCurve_one_eq` at the equal-revenue law: the right slope integrates to `0`, so the endpoint
term `limitAtZero = 1` is all of `revenueCurve 1 = 1`. -/

example : revenueCurve equalRevenue 1 = 1 ∧ limitAtZero (revenueCurve equalRevenue) = 1 ∧
    revenueCurve equalRevenue 1 = limitAtZero (revenueCurve equalRevenue) +
      ∫ q in (0 : ℝ)..1, rightSlope (revenueCurve equalRevenue) q :=
  ⟨revenueCurve_equalRevenue ⟨one_pos, le_rfl⟩, limitAtZero_equalRevenue,
    revenueCurve_one_eq equalRevenue_Iio_zero isRegular_equalRevenue⟩

/-! ### Axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.continuousOn_revenueCurve_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.continuousOn_revenueCurve_Ioo

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.quantilePrice_le_of_forall_acceptProb_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.quantilePrice_le_of_forall_acceptProb_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.limitAtZero_add_integral_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.limitAtZero_add_integral_le_mul

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_eagerReserve_pay_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.integral_eagerReserve_pay_ge

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_eagerReserve_pay_ge_quantile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.integral_eagerReserve_pay_ge_quantile

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.interimAlloc_eagerReserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.interimAlloc_eagerReserve

end MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveLower
