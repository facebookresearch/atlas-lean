/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.InterimOfDominant
public import MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalRevenue
public import MathlibExt.GameTheory.MechanismDesign.UniformTwoReserve
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The optimal auction for two independent uniform buyers

For two buyers with independent `U[0,1]` values, the largest expected revenue of a feasible,
Bayesian incentive-compatible and interim individually rational randomized single-item mechanism
is `5 / 12`, and the second-price auction with reserve `1 / 2` attains it.

`IsUniformTwoAdmissible p x` collects the hypotheses of `uniformTwo_revenue_le`. The
second-price auction with any reserve `r` satisfies them (`isUniformTwoAdmissible_reserve`): its
rules are written per bidder (`reserveAllocation_finTwo_zero` and the three companions), are
measurable, feasible at every profile, DSIC and ex-post individually rational, and
`QuasilinearMechanism.isIncentiveCompatibleOn_interim_of_isDSIC` and
`QuasilinearMechanism.truthfulUtility_interim_nonneg_of_isIndividuallyRational` carry the last two
properties to the interim rules. At `r = 1 / 2` its expected receipt is `5 / 12`
(`uniformTwoReserveRevenue_half`), so the upper bound `uniformTwo_revenue_le` is attained
(`uniformTwo_optimalRevenue`).

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58--73: Sections 4--6.
* T. Roughgarden, CS364A lecture notes, Fall 2013, Lectures 5 and 6.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

open SingleParameter

/-- The product of two `U[0,1]` laws. -/
local notation "μ₂" => Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)

/-- **Admissible mechanisms for two uniform buyers.** Each bidder's allocation `t ↦ p t i` is
measurable on `Fin 2 → ℝ`, and the allocations are nonnegative and sum to at most `1` at every
profile; each bidder's payment `t ↦ x t i` is integrable, and so is its own-report slice
`t ↦ x (Function.update t i s) i` at every report `s ∈ [0, 1]`, all under the product of two
`U[0,1]` laws; and each bidder's interim rules under that law are incentive compatible and
individually rational on `[0, 1]`. These are the hypotheses of `uniformTwo_revenue_le`. -/
def IsUniformTwoAdmissible (p x : (Fin 2 → ℝ) → Fin 2 → ℝ) : Prop :=
  (∀ i, Measurable fun t => p t i) ∧ (∀ t i, 0 ≤ p t i) ∧ (∀ t, ∑ i, p t i ≤ 1) ∧
    (∀ i, Integrable (fun t => x t i) μ₂) ∧
    (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, Integrable (fun t => x (Function.update t i s) i) μ₂) ∧
    (∀ i, IsIncentiveCompatibleOn (interimAlloc μ₂ p i) (interimPayment μ₂ x i) 0 1) ∧
    (∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ truthfulUtility (interimAlloc μ₂ p i) (interimPayment μ₂ x i) s)

/-! ### The reserve rules per bidder -/

theorem reserveAllocation_finTwo_zero (r : ℝ) (b : Fin 2 → ℝ) :
    reserveAllocation r b 0 = if r ≤ b 0 ∧ b 1 ≤ b 0 then 1 else 0 := by
  unfold reserveAllocation
  rw [vickreyWinner_bid_finTwo b, vickreyWinner_finTwo b]
  by_cases h : b 1 ≤ b 0
  · rw [max_eq_left h]
    by_cases hr : r ≤ b 0 <;> simp [h, hr]
  · rw [max_eq_right (not_le.1 h).le]
    by_cases hr : r ≤ b 1 <;> simp [h, hr]

theorem reserveAllocation_finTwo_one (r : ℝ) (b : Fin 2 → ℝ) :
    reserveAllocation r b 1 = if r ≤ b 1 ∧ b 0 < b 1 then 1 else 0 := by
  unfold reserveAllocation
  rw [vickreyWinner_bid_finTwo b, vickreyWinner_finTwo b]
  by_cases h : b 1 ≤ b 0
  · rw [max_eq_left h]
    by_cases hr : r ≤ b 0 <;> simp [h, hr, not_lt.2 h]
  · have h' : b 0 < b 1 := not_le.1 h
    rw [max_eq_right h'.le]
    by_cases hr : r ≤ b 1 <;> simp [h, h', hr]

theorem reservePayment_finTwo_zero (r : ℝ) (b : Fin 2 → ℝ) :
    reservePayment r b 0 = if r ≤ b 0 ∧ b 1 ≤ b 0 then max r (b 1) else 0 := by
  unfold reservePayment
  rw [vickreyWinner_bid_finTwo b, vickreyWinner_finTwo b, vickreyPrice_finTwo b]
  by_cases h : b 1 ≤ b 0
  · rw [max_eq_left h, min_eq_right h]
    by_cases hr : r ≤ b 0 <;> simp [h, hr]
  · rw [max_eq_right (not_le.1 h).le]
    by_cases hr : r ≤ b 1 <;> simp [h, hr]

theorem reservePayment_finTwo_one (r : ℝ) (b : Fin 2 → ℝ) :
    reservePayment r b 1 = if r ≤ b 1 ∧ b 0 < b 1 then max r (b 0) else 0 := by
  unfold reservePayment
  rw [vickreyWinner_bid_finTwo b, vickreyWinner_finTwo b, vickreyPrice_finTwo b]
  by_cases h : b 1 ≤ b 0
  · rw [max_eq_left h]
    by_cases hr : r ≤ b 0 <;> simp [h, hr, not_lt.2 h]
  · have h' : b 0 < b 1 := not_le.1 h
    rw [max_eq_right h'.le, min_eq_left h'.le]
    by_cases hr : r ≤ b 1 <;> simp [h, h', hr]

/-! ### Ex-post properties -/

theorem measurable_reserveAllocation_finTwo (r : ℝ) (i : Fin 2) :
    Measurable fun b : Fin 2 → ℝ => reserveAllocation r b i := by
  fin_cases i
  · simp only [Fin.zero_eta, reserveAllocation_finTwo_zero]
    exact Measurable.ite ((measurableSet_le measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0))) measurable_const
      measurable_const
  · simp only [Fin.mk_one, reserveAllocation_finTwo_one]
    exact Measurable.ite ((measurableSet_le measurable_const (measurable_pi_apply 1)).inter
      (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1))) measurable_const
      measurable_const

theorem measurable_reservePayment_finTwo (r : ℝ) (i : Fin 2) :
    Measurable fun b : Fin 2 → ℝ => reservePayment r b i := by
  fin_cases i
  · simp only [Fin.zero_eta, reservePayment_finTwo_zero]
    exact Measurable.ite ((measurableSet_le measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)))
      (measurable_const.max (measurable_pi_apply 1)) measurable_const
  · simp only [Fin.mk_one, reservePayment_finTwo_one]
    exact Measurable.ite ((measurableSet_le measurable_const (measurable_pi_apply 1)).inter
      (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)))
      (measurable_const.max (measurable_pi_apply 0)) measurable_const

theorem reserveAllocation_finTwo_mem (r : ℝ) (b : Fin 2 → ℝ) (i : Fin 2) :
    reserveAllocation r b i ∈ Icc (0 : ℝ) 1 := by
  fin_cases i
  · simp only [Fin.zero_eta, reserveAllocation_finTwo_zero]
    split_ifs <;> simp
  · simp only [Fin.mk_one, reserveAllocation_finTwo_one]
    split_ifs <;> simp

/-- For any reserve `r`, when both bids lie in `[0, 1]`, each payment of the two-bidder
second-price auction with reserve `r` lies in `[0, 1]`: a winner pays at least the other bid and
at most its own, and a loser pays `0`. -/
theorem reservePayment_finTwo_mem (r : ℝ) {b : Fin 2 → ℝ} (hb : ∀ j, b j ∈ Icc (0 : ℝ) 1)
    (i : Fin 2) : reservePayment r b i ∈ Icc (0 : ℝ) 1 := by
  have h0 := hb 0
  have h1 := hb 1
  fin_cases i
  · simp only [Fin.zero_eta, reservePayment_finTwo_zero]
    split_ifs with h
    · exact ⟨h1.1.trans (le_max_right _ _), max_le (h.1.trans h0.2) h1.2⟩
    · simp
  · simp only [Fin.mk_one, reservePayment_finTwo_one]
    split_ifs with h
    · exact ⟨h0.1.trans (le_max_right _ _), max_le (h.1.trans h1.2) h0.2⟩
    · simp

/-- **The second-price auction with reserve `r`** for two bidders, as a quasilinear mechanism
with allocations `reserveAllocation r` and payments `reservePayment r`. Its feasible set is the
nonnegative allocations that sum to at most `1`, which these allocations satisfy at every
profile. -/
noncomputable def reserveMechanism (r : ℝ) :
    QuasilinearMechanism (Fin 2) {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} where
  alloc := reserveAllocation r
  pay := reservePayment r
  alloc_mem b _ := by
    refine ⟨fun i => (reserveAllocation_finTwo_mem r b i).1, ?_⟩
    rw [sum_reserveAllocation]
    split <;> norm_num

/-- **The second-price auction with reserve is DSIC** for two bidders, for every real reserve
`r`: for a bidder with a nonnegative value, bidding that value is at least as good as any other
nonnegative bid, whatever the nonnegative bid of the other bidder. -/
theorem reserveMechanism_isDSIC (r : ℝ) : (reserveMechanism r).IsDSIC := by
  intro i v b' b hv _ _
  fin_cases i
  · simp only [Fin.zero_eta, QuasilinearMechanism.utility, reserveMechanism,
      reserveAllocation_finTwo_zero, reservePayment_finTwo_zero, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    split_ifs with h₁ h₂ h₂ <;> simp only [mul_one, mul_zero, sub_zero]
    · exact le_rfl
    · have : v < max r (b 1) := by
        rcases not_and_or.1 h₂ with h | h
        · exact lt_max_of_lt_left (not_le.1 h)
        · exact lt_max_of_lt_right (not_le.1 h)
      linarith
    · linarith [max_le h₂.1 h₂.2]
    · exact le_rfl
  · simp only [Fin.mk_one, QuasilinearMechanism.utility, reserveMechanism,
      reserveAllocation_finTwo_one, reservePayment_finTwo_one, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    split_ifs with h₁ h₂ h₂ <;> simp only [mul_one, mul_zero, sub_zero]
    · exact le_rfl
    · have : v ≤ max r (b 0) := by
        rcases not_and_or.1 h₂ with h | h
        · exact (not_le.1 h).le.trans (le_max_left _ _)
        · exact (not_lt.1 h).trans (le_max_right _ _)
      linarith
    · linarith [max_le h₂.1 h₂.2.le]
    · exact le_rfl

/-- **The second-price auction with reserve is individually rational** for two bidders, for
every real reserve `r`: a bidder with a nonnegative value who bids it gets nonnegative utility at
every nonnegative profile of the other bid. -/
theorem reserveMechanism_isIndividuallyRational (r : ℝ) :
    (reserveMechanism r).IsIndividuallyRational := by
  intro i v b _ _
  fin_cases i
  · simp only [Fin.zero_eta, QuasilinearMechanism.utility, reserveMechanism,
      reserveAllocation_finTwo_zero, reservePayment_finTwo_zero, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    split_ifs with h
    · linarith [max_le h.1 h.2]
    · simp
  · simp only [Fin.mk_one, QuasilinearMechanism.utility, reserveMechanism,
      reserveAllocation_finTwo_one, reservePayment_finTwo_one, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    split_ifs with h
    · linarith [max_le h.1 h.2.le]
    · simp

/-! ### Admissibility and optimality -/

private theorem isProbabilityMeasure_unitInterval' :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

private theorem ae_forall_mem_unitInterval : ∀ᵐ t ∂μ₂, ∀ j, t j ∈ Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro j
  exact Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Icc)

private theorem ae_forall_update_mem {i : Fin 2} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂μ₂, ∀ j, Function.update t i s j ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [ae_forall_mem_unitInterval] with t ht j
  by_cases hj : j = i
  · subst hj
    simpa using hs
  · simpa [Function.update_of_ne hj] using ht j

private theorem integrable_of_ae_mem {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g)
    (hb : ∀ᵐ t ∂μ₂, g t ∈ Icc (0 : ℝ) 1) : Integrable g μ₂ := by
  have := isProbabilityMeasure_unitInterval'
  refine Integrable.of_bound hg.aestronglyMeasurable 1 ?_
  filter_upwards [hb] with t ht
  rw [Real.norm_of_nonneg ht.1]
  exact ht.2

/-- **The second-price auction with any reserve is admissible** for two independent `U[0,1]`
buyers: for every real reserve `r`, its rules satisfy `IsUniformTwoAdmissible`. -/
theorem isUniformTwoAdmissible_reserve (r : ℝ) :
    IsUniformTwoAdmissible (reserveAllocation r) (reservePayment r) := by
  have hpay : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      Integrable (fun t => reservePayment r (Function.update t i s) i) μ₂ := fun i s hs =>
    integrable_of_ae_mem ((measurable_reservePayment_finTwo r i).comp
      (measurable_update_left : Measurable fun t : Fin 2 → ℝ => Function.update t i s))
      (by filter_upwards [ae_forall_update_mem hs] with t ht
          exact reservePayment_finTwo_mem r ht i)
  have halloc : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      Integrable (fun t => reserveAllocation r (Function.update t i s) i) μ₂ := fun i s _ =>
    integrable_of_ae_mem ((measurable_reserveAllocation_finTwo r i).comp
      (measurable_update_left : Measurable fun t : Fin 2 → ℝ => Function.update t i s))
      (ae_of_all _ fun t => reserveAllocation_finTwo_mem r _ i)
  have hnn : ∀ᵐ t ∂μ₂, ∀ j, 0 ≤ t j := by
    filter_upwards [ae_forall_mem_unitInterval] with t ht j
    exact (ht j).1
  refine ⟨measurable_reserveAllocation_finTwo r, fun t i => (reserveAllocation_finTwo_mem r t i).1,
    fun t => ?_, fun i => ?_, hpay, fun i => ?_, fun i s hs => ?_⟩
  · rw [sum_reserveAllocation]
    split_ifs <;> norm_num
  · exact integrable_of_ae_mem (measurable_reservePayment_finTwo r i)
      (by filter_upwards [ae_forall_mem_unitInterval] with t ht
          exact reservePayment_finTwo_mem r ht i)
  · exact (reserveMechanism r).isIncentiveCompatibleOn_interim_of_isDSIC
      (reserveMechanism_isDSIC r) μ₂ hnn le_rfl i (halloc i) (hpay i)
  · exact (reserveMechanism r).truthfulUtility_interim_nonneg_of_isIndividuallyRational
      (reserveMechanism_isIndividuallyRational r) μ₂ hnn i hs.1 (halloc i s hs) (hpay i s hs)

/-- **The optimal revenue for two uniform buyers is `5 / 12`.** Among admissible mechanisms
(`IsUniformTwoAdmissible`: feasible, measurable, Bayesian incentive-compatible and interim
individually rational, with integrable payments and payment slices) for two independent `U[0,1]`
buyers, the largest expected sum of payments is `5 / 12`, and some admissible mechanism attains
it. The second-price auction with reserve `1 / 2` is such a mechanism, by
`isUniformTwoAdmissible_reserve` and `uniformTwoReserveRevenue_half`. -/
theorem uniformTwo_optimalRevenue :
    IsGreatest {R | ∃ p x, IsUniformTwoAdmissible p x ∧ ∫ t, ∑ i, x t i ∂μ₂ = R} (5 / 12) := by
  refine ⟨⟨reserveAllocation (1 / 2), reservePayment (1 / 2), isUniformTwoAdmissible_reserve _,
    uniformTwoReserveRevenue_half⟩, ?_⟩
  rintro R ⟨p, x, ⟨hpm, hp0, hfeas, hx, hxs, hIC, hIR⟩, rfl⟩
  exact uniformTwo_revenue_le hpm hp0 hfeas hx hxs hIC hIR

/-- **No admissible mechanism beats the reserve-`1 / 2` auction.** Every admissible mechanism
for two independent `U[0,1]` buyers raises at most the expected revenue of the second-price
auction with reserve `1 / 2`. That this auction is itself admissible is
`isUniformTwoAdmissible_reserve`. -/
theorem integral_sum_le_reserveHalf {p x : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (h : IsUniformTwoAdmissible p x) :
    ∫ t, ∑ i, x t i ∂μ₂ ≤ ∫ t, ∑ i, reservePayment (1 / 2) t i ∂μ₂ := by
  rw [show (∫ t, ∑ i, reservePayment (1 / 2) t i ∂μ₂) = 5 / 12 from
    uniformTwoReserveRevenue_half]
  exact uniformTwo_optimalRevenue.2 ⟨p, x, h, rfl⟩

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
