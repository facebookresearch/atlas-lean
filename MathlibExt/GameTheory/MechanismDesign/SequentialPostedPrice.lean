/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.PersonalizedSequentialPostedPrice
public import MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism
public import MathlibExt.Probability.OptimalStopping.SingleThresholdProphet

import Mathlib.Tactic.Linarith

/-!
# Sequential posted prices and the prophet inequality

One item is offered to finitely many bidders in a fixed order `ι`, at a posted price `p` that
the mechanism fixes before it sees any bid. A bidder accepts exactly when its bid lies in the
acceptance set `A`; the set lies between `(p, ∞)` and `[p, ∞)`, so the two tie decisions at a bid
equal to `p` are both covered. The first accepting bidder receives the item and pays `p`;
everybody else receives nothing and pays nothing, and the item stays unsold when nobody
accepts.

* `SequentialPostedPrice.mechanism p A` is a `QuasilinearMechanism` whose allocations are the
  zero vector or a unit vector (`mem_singleItemAllocations`).
* It is dominant-strategy incentive compatible and individually rational
  (`mechanism_isDSIC`, `mechanism_isIndividuallyRational`): the offer a bidder faces does not
  depend on its own bid.
* Its welfare at a value profile is exactly the reward `ProbabilityTheory.singleThresholdReward`
  of the first-accept stopping rule (`welfare_eq_singleThresholdReward`). With independent
  nonnegative integrable values and the report-independent price `p = E[max]/2`, truthful
  bidding therefore earns expected welfare at least half the expected maximum value
  (`expected_welfare_ge_half_expected_max`, from
  `ProbabilityTheory.single_threshold_prophet_inequality`).
* The factor one half cannot be improved for this mechanism (`welfare_two_prize_le_one`,
  `half_is_sharp`), from `ProbabilityTheory.single_threshold_prophet_two_prize_sharpness`.

The guarantee is about welfare, the value of the bidder who gets the item. The revenue is
`p` times the probability of a sale (`revenue_eq`); it is not bounded below by half the
expected maximum value in general.

## References

* B. Lucier, *An economic view of prophet inequalities*, ACM SIGecom Exchanges 16(1), 2017,
  §2 and Theorem 3.1.
* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013, Lecture 6.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign

/-- **Single-item allocations.** The zero vector (no sale) and the unit vectors (one bidder
receives the item). -/
def singleItemAllocations (ι : Type*) [DecidableEq ι] : Set (ι → ℝ) :=
  insert 0 (unitVectors ι)

namespace SequentialPostedPrice

variable {ι : Type*} [LinearOrder ι]

/-- **First acceptance.** Bidder `i` bids in `A` and no earlier bidder does. -/
def Accepts (A : Set ℝ) (b : ι → ℝ) (i : ι) : Prop :=
  b i ∈ A ∧ ∀ j, j < i → b j ∉ A

/-- **Allocation of the sequential posted-price mechanism.** Bidder `i` receives the item iff
it is the first bidder whose bid lies in `A`. -/
noncomputable def alloc (A : Set ℝ) (b : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if Accepts A b i then 1 else 0

/-- **Payments.** The bidder who receives the item pays the posted price `p`; nobody else
pays. -/
noncomputable def pay (p : ℝ) (A : Set ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  p * alloc A b i

/-- **Welfare.** The total value `∑ i, bᵢ xᵢ` of the allocation at the profile `b`, read as
true values. -/
noncomputable def welfare [Fintype ι] (A : Set ℝ) (b : ι → ℝ) : ℝ :=
  ∑ i, b i * alloc A b i

/-- **Revenue.** The total payment collected at the profile `b`. -/
noncomputable def revenue [Fintype ι] (p : ℝ) (A : Set ℝ) (b : ι → ℝ) : ℝ :=
  ∑ i, pay p A b i

open Classical in
theorem alloc_eq_ite {A : Set ℝ} {b : ι → ℝ} (i : ι) :
    alloc A b i = if Accepts A b i then 1 else 0 := rfl

theorem accepts_unique {A : Set ℝ} {b : ι → ℝ} {i j : ι} (hi : Accepts A b i)
    (hj : Accepts A b j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hi.1 (hj.2 i h)
  · exact h
  · exact absurd hj.1 (hi.2 j h)

/-- Some bidder accepts first iff some bid lies in `A`: the first such bidder in the order. -/
theorem exists_accepts_iff [Finite ι] {A : Set ℝ} {b : ι → ℝ} :
    (∃ i, Accepts A b i) ↔ ∃ i, b i ∈ A := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.1⟩
  · rintro ⟨i, hi⟩
    let s := Finset.univ.filter fun j => b j ∈ A
    have hs : s.Nonempty := ⟨i, by simp [s, hi]⟩
    refine ⟨s.min' hs, ?_, fun j hj hjA => ?_⟩
    · have := s.min'_mem hs
      simpa [s] using this
    · exact (not_le_of_gt hj) (s.min'_le j (by simp [s, hjA]))

theorem alloc_eq_single {A : Set ℝ} {b : ι → ℝ} {j : ι} (hj : Accepts A b j) :
    alloc A b = Pi.single j 1 := by
  classical
  funext i
  rw [alloc_eq_ite, Pi.single_apply]
  by_cases h : i = j
  · subst h
    simp [hj]
  · have hn : ¬ Accepts A b i := fun hi => h (accepts_unique hi hj)
    simp [h, hn]

theorem alloc_eq_zero {A : Set ℝ} {b : ι → ℝ} (h : ∀ i, b i ∉ A) : alloc A b = 0 := by
  classical
  funext i
  have hn : ¬ Accepts A b i := fun hi => h i hi.1
  simp [alloc_eq_ite, hn]

/-- **Feasibility.** The allocation is the zero vector or a unit vector, for every profile. -/
theorem mem_singleItemAllocations [Finite ι] (A : Set ℝ) (b : ι → ℝ) :
    alloc A b ∈ singleItemAllocations ι := by
  by_cases h : ∃ i, b i ∈ A
  · obtain ⟨j, hj⟩ := exists_accepts_iff.mpr h
    exact Or.inr ⟨j, (alloc_eq_single hj).symm⟩
  · exact Or.inl (alloc_eq_zero fun i hi => h ⟨i, hi⟩)

open Classical in
/-- **The item is sold iff some bid lies in `A`.** -/
theorem sum_alloc [Fintype ι] (A : Set ℝ) (b : ι → ℝ) :
    ∑ i, alloc A b i = if ∃ i, b i ∈ A then 1 else 0 := by
  split_ifs with h
  · obtain ⟨j, hj⟩ := exists_accepts_iff.mpr h
    rw [alloc_eq_single hj]
    simp
  · rw [alloc_eq_zero fun i hi => h ⟨i, hi⟩]
    simp

open Classical in
/-- **Revenue is the price times the sale indicator.** -/
theorem revenue_eq [Fintype ι] (p : ℝ) (A : Set ℝ) (b : ι → ℝ) :
    revenue p A b = if ∃ i, b i ∈ A then p else 0 := by
  rw [revenue]
  simp only [pay, ← Finset.mul_sum, sum_alloc]
  split_ifs <;> simp

open Classical in
/-- **The offer does not depend on the own bid.** Changing bidder `i`'s bid to `z` decides its
allocation only through `z ∈ A`; the earlier bids are unchanged. -/
theorem alloc_update_self (A : Set ℝ) (b : ι → ℝ) (i : ι) (z : ℝ) :
    alloc A (Function.update b i z) i = if z ∈ A ∧ ∀ j, j < i → b j ∉ A then 1 else 0 := by
  classical
  rw [alloc_eq_ite]
  have h : Accepts A (Function.update b i z) i ↔ z ∈ A ∧ ∀ j, j < i → b j ∉ A := by
    unfold Accepts
    rw [Function.update_self]
    refine and_congr Iff.rfl (forall_congr' fun j => imp_congr_right fun hj => ?_)
    rw [Function.update_of_ne (ne_of_lt hj)]
  simp only [h]

/-- **The sequential posted-price mechanism** at price `p` with acceptance set `A`, as a
single-parameter quasilinear mechanism. -/
noncomputable def mechanism [Finite ι] (p : ℝ) (A : Set ℝ) :
    QuasilinearMechanism ι (singleItemAllocations ι) where
  alloc := alloc A
  pay := pay p A
  alloc_mem b _ := mem_singleItemAllocations A b

open Classical in
private theorem utility_update [Finite ι] (p : ℝ) (A : Set ℝ) (i : ι) (v z : ℝ) (b : ι → ℝ) :
    (mechanism p A).utility i v (Function.update b i z) =
      if z ∈ A ∧ ∀ j, j < i → b j ∉ A then v - p else 0 := by
  classical
  change v * alloc A _ i - p * alloc A _ i = _
  rw [alloc_update_self]
  split_ifs <;> ring

/-- **Dominant-strategy incentive compatibility.** For any price `p` and any acceptance set
between `(p, ∞)` and `[p, ∞)`, truthful bidding is a dominant strategy. -/
theorem mechanism_isDSIC [Finite ι] {p : ℝ} {A : Set ℝ} (hlo : Ioi p ⊆ A) (hhi : A ⊆ Ici p) :
    (mechanism (ι := ι) p A).IsDSIC := by
  classical
  intro i v z b _ _ _
  rw [utility_update, utility_update]
  by_cases hR : ∀ j, j < i → b j ∉ A
  · by_cases hz : z ∈ A <;> by_cases hv : v ∈ A
    · rw [ite_eq_left ⟨hz, hR⟩, ite_eq_left ⟨hv, hR⟩]
    · have : v ≤ p := le_of_not_gt fun h => hv (hlo h)
      rw [ite_eq_left ⟨hz, hR⟩, ite_eq_right fun h => hv h.1]
      linarith
    · have : p ≤ v := hhi hv
      rw [ite_eq_right fun h => hz h.1, ite_eq_left ⟨hv, hR⟩]
      linarith
    · rw [ite_eq_right fun h => hz h.1, ite_eq_right fun h => hv h.1]
  · rw [ite_eq_right fun h => hR h.2, ite_eq_right fun h => hR h.2]

/-- **Individual rationality.** A truthful bidder never gets negative utility: it buys only at
a value of at least `p`. -/
theorem mechanism_isIndividuallyRational [Finite ι] {p : ℝ} {A : Set ℝ} (hhi : A ⊆ Ici p) :
    (mechanism (ι := ι) p A).IsIndividuallyRational := by
  classical
  intro i v b _ _
  rw [utility_update]
  split_ifs with h
  · exact sub_nonneg.mpr (hhi h.1)
  · exact le_rfl

/-- **Welfare is the first-accept reward.** At every outcome `ω`, the welfare of the mechanism
at the value profile `X · ω` is the reward of accepting the first value in `A`. -/
theorem welfare_eq_singleThresholdReward [Fintype ι] {Ω : Type*} (X : ι → Ω → ℝ) (A : Set ℝ)
    (ω : Ω) :
    welfare A (fun i => X i ω) = ProbabilityTheory.singleThresholdReward X A ω := by
  classical
  unfold welfare ProbabilityTheory.singleThresholdReward
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [alloc_eq_ite]
  by_cases h : Accepts A (fun j => X j ω) i
  · rw [ite_eq_left h, Set.indicator_of_mem
      (show ω ∈ {η | X i η ∈ A ∧ ∀ j, j < i → X j η ∉ A} from h)]
    ring
  · rw [ite_eq_right h, Set.indicator_of_notMem
      (show ω ∉ {η | X i η ∈ A ∧ ∀ j, j < i → X j η ∉ A} from h)]
    ring

/-- **Prophet inequality for sequential posted prices.** For independent, almost surely
nonnegative, measurable, integrable values, post the price `p = E[max]/2`, which depends on
the distribution only, not on the bids. The mechanism is DSIC and individually rational, and
under truthful bidding its expected welfare is at least `p`, for both tie decisions at `p`. -/
theorem expected_welfare_ge_half_expected_max [Fintype ι] {Ω : Type*} [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hint : ∀ i, Integrable (X i) μ) (hpos : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω)
    (hind : ProbabilityTheory.iIndepFun X μ) :
    let p := (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω) ∂μ) / 2
    ∀ A : Set ℝ, MeasurableSet A → Ioi p ⊆ A → A ⊆ Ici p →
      (mechanism (ι := ι) p A).IsDSIC ∧ (mechanism (ι := ι) p A).IsIndividuallyRational ∧
        p ≤ ∫ ω, welfare A (fun i => X i ω) ∂μ := by
  intro p A hA hlo hhi
  refine ⟨mechanism_isDSIC hlo hhi, mechanism_isIndividuallyRational hhi, ?_⟩
  simp_rw [welfare_eq_singleThresholdReward]
  exact ProbabilityTheory.single_threshold_prophet_inequality X hX hint hpos hind A hA hlo hhi

open Classical in
/-- **Allocation with two bidders.** The first bidder buys iff its bid is in `A`. -/
theorem alloc_fin_two_zero (A : Set ℝ) (x y : ℝ) :
    alloc A ![x, y] 0 = if x ∈ A then 1 else 0 := by
  classical
  rw [alloc_eq_ite]
  simp [Accepts]

open Classical in
/-- **Allocation with two bidders.** The second bidder buys iff its bid is in `A` and the
first bid is not. -/
theorem alloc_fin_two_one (A : Set ℝ) (x y : ℝ) :
    alloc A ![x, y] 1 = if y ∈ A ∧ x ∉ A then 1 else 0 := by
  classical
  rw [alloc_eq_ite]
  have h : Accepts A ![x, y] 1 ↔ y ∈ A ∧ x ∉ A := by
    simp only [Accepts, Fin.forall_fin_two]
    simp
  simp only [h]

open Classical in
/-- **Welfare with two bidders.** -/
theorem welfare_fin_two (A : Set ℝ) (x y : ℝ) :
    welfare A ![x, y] = if x ∈ A then x else if y ∈ A then y else 0 := by
  classical
  rw [welfare, Fin.sum_univ_two, alloc_fin_two_zero, alloc_fin_two_one]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]

/-- **No acceptance set beats welfare one on the two-prize instance.** The first value is `1`;
the second is `1/ε` with probability `ε` and `0` otherwise. For every acceptance set `A`, in
particular for every posted price and either tie decision, the expected welfare of the
sequential posted-price mechanism is at most `1`, while the expected maximum value is
`2 - ε`. -/
theorem welfare_two_prize_le_one (ε : Set.Icc (0 : ℝ) 1) (hε : 0 < (ε : ℝ)) :
    let μ := ProbabilityTheory.bernoulliMeasure ((ε : ℝ)⁻¹) 0 ε
    (∫ x, max (1 : ℝ) x ∂μ) = 2 - (ε : ℝ) ∧
    ∀ A : Set ℝ, (∫ x, welfare A ![1, x] ∂μ) ≤ 1 := by
  classical
  intro μ
  obtain ⟨hmax, hpol⟩ := ProbabilityTheory.single_threshold_prophet_two_prize_sharpness ε hε
  refine ⟨hmax, fun A => ?_⟩
  have h := hpol (fun x => decide (x ∈ A)) (fun _ y => decide (y ∈ A))
  have he : (fun x => welfare A ![1, x]) = fun x =>
      if decide ((1 : ℝ) ∈ A) then (1 : ℝ) else if decide (x ∈ A) then x else 0 := by
    funext x
    rw [welfare_fin_two]
    simp
  rw [he]
  exact h

/-- **The factor one half is sharp.** For every `c > 1/2` there is an instance with two
independent nonnegative values on which no acceptance set, and so no posted price, earns
expected welfare `c` times the expected maximum. -/
theorem half_is_sharp {c : ℝ} (hc : 1 / 2 < c) :
    ∃ (ε : Set.Icc (0 : ℝ) 1), 0 < (ε : ℝ) ∧
      let μ := ProbabilityTheory.bernoulliMeasure ((ε : ℝ)⁻¹) 0 ε
      ∀ A : Set ℝ, (∫ x, welfare A ![1, x] ∂μ) < c * ∫ x, max (1 : ℝ) x ∂μ := by
  have hc0 : 0 < c := by linarith
  have hd : 0 < 2 - 1 / c := by
    rw [sub_pos, div_lt_iff₀ hc0]
    linarith
  let e : ℝ := min 1 ((2 - 1 / c) / 2)
  have he0 : 0 < e := lt_min one_pos (by linarith)
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e ≤ (2 - 1 / c) / 2 := min_le_right _ _
  refine ⟨⟨e, he0.le, he1⟩, he0, ?_⟩
  intro μ A
  obtain ⟨hmax, hle⟩ := welfare_two_prize_le_one ⟨e, he0.le, he1⟩ he0
  refine (hle A).trans_lt ?_
  rw [hmax]
  have h1 : 1 / c < 2 - e := by
    have : e < 2 - 1 / c := by linarith
    linarith
  have := (div_lt_iff₀ hc0).mp h1
  change (1 : ℝ) < c * (2 - e)
  linarith

end SequentialPostedPrice

end MathlibExt.GameTheory.MechanismDesign

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- At a common price, an arbitrary-order offer selects the first bidder in the inclusive
acceptance set after bids are placed in offer order. -/
theorem isFirstAcceptor_const_iff_accepts {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : ℝ)
    (b : Fin n → ℝ) (i : Fin n) :
    IsFirstAcceptor σ (fun _ => p) b i ↔
      SequentialPostedPrice.Accepts (Set.Ici p) (b ∘ σ) (σ.symm i) := by
  rw [isFirstAcceptor_iff_perm, isFirstAcceptor_one_iff]
  simp only [Function.comp_apply, Equiv.apply_symm_apply, SequentialPostedPrice.Accepts,
    Set.mem_Ici, not_le]

/-- At a common price with ties accepted, the posted-price mechanisms collect the same
revenue at every bid profile, regardless of the order used for the personal offers. -/
theorem sum_pay_const_eq_threshold_revenue {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : ℝ)
    (b : Fin n → ℝ) :
    ∑ i, (sequentialPostedPrice σ (fun _ => p)).pay b i =
      SequentialPostedPrice.revenue p (Set.Ici p) b := by
  classical
  simp only [sum_pay_sequentialPostedPrice_const, SequentialPostedPrice.revenue_eq, Set.mem_Ici]

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
