/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
open MathlibExt.GameTheory.MechanismDesign SingleItemPricing
open MathlibExt.Analysis.ODE (solidSimplex zero_mem_solidSimplex)

/-! ## Incentives and feasibility -/

/-- Three bidders, unequal prices and a cyclic order: DSIC, individually rational and
normalized. -/
example :
    (sequentialPostedPrice (finRotate 3) ![1, 0, 5]).IsDSIC ∧
      (sequentialPostedPrice (finRotate 3) ![1, 0, 5]).IsIndividuallyRational ∧
      (sequentialPostedPrice (finRotate 3) ![1, 0, 5]).IsNormalized :=
  ⟨sequentialPostedPrice_isDSIC _ _, sequentialPostedPrice_isIndividuallyRational _ _,
    sequentialPostedPrice_isNormalized _ _ fun i => by fin_cases i <;> simp⟩

/-- Cycling the order `0,1,2` to `1,2,0` makes bidder `1` the first acceptor; using the
inverse cycle instead would make bidder `2` pay its different price. -/
example : (sequentialPostedPrice (finRotate 3) ![3, 4, 5]).pay ![9, 9, 9] 1 = 4 := by
  have hfirst : (finRotate 3).symm 1 = 0 := by decide
  have h : IsFirstAcceptor (finRotate 3) ![3, 4, 5] ![9, 9, 9] 1 := by
    refine ⟨by norm_num, fun j hj => ?_⟩
    rw [hfirst] at hj
    exact (Fin.not_lt_zero _ hj).elim
  simpa using sequentialPostedPrice_pay_of_isFirstAcceptor h

/-- Jin et al.'s order convention is the inverse one: their `SPM(finRotate 3, p)` is
`sequentialPostedPrice (finRotate 3).symm p`, which offers bidder `2` first, so at the same bids
bidder `2` buys at its own price `5`. -/
example : (sequentialPostedPrice (finRotate 3).symm ![3, 4, 5]).pay ![9, 9, 9] 2 = 5 := by
  have hfirst : (finRotate 3).symm.symm 2 = 0 := by decide
  have h : IsFirstAcceptor (finRotate 3).symm ![3, 4, 5] ![9, 9, 9] 2 := by
    refine ⟨by norm_num, fun j hj => ?_⟩
    rw [hfirst] at hj
    exact (Fin.not_lt_zero _ hj).elim
  simpa using sequentialPostedPrice_pay_of_isFirstAcceptor h

/-- Every allocation lies in the solid simplex, even at a negative bid profile. -/
example (σ : Equiv.Perm (Fin 4)) (p : Fin 4 → ℝ) :
    (sequentialPostedPrice σ p).alloc (fun _ => -1) ∈ solidSimplex (Fin 4) :=
  sequentialPostedPrice_alloc_mem _ _ _

/-- Unit vectors lie in the solid simplex, and so does the zero vector, which is no unit
vector. -/
example : unitVectors (Fin 2) ⊆ solidSimplex (Fin 2) ∧
    (0 : Fin 2 → ℝ) ∈ solidSimplex (Fin 2) ∧ (0 : Fin 2 → ℝ) ∉ unitVectors (Fin 2) := by
  refine ⟨unitVectors_subset_solidSimplex _, zero_mem_solidSimplex _, ?_⟩
  rintro ⟨i, hi⟩
  have := congrFun hi i
  simp at this

/-- A feasible allocation need not be deterministic: `(1/2, 1/2)` lies in the solid simplex. -/
example : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ solidSimplex (Fin 2) := by
  refine ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- Over-allocation is infeasible: `(1, 1/2)` has total `3/2 > 1`. -/
example : (![1, 1 / 2] : Fin 2 → ℝ) ∉ solidSimplex (Fin 2) := by
  rintro ⟨-, h⟩
  norm_num [Fin.sum_univ_two] at h

/-! ## Ties at a common price: the order picks the winner, not the revenue -/

/-- Both bids equal the common price `2`. In the identity order bidder `0` is offered first,
accepts at equality, gets the item and pays `2`. -/
example :
    (sequentialPostedPrice 1 fun _ => (2 : ℝ)).alloc ![2, 2] = ![1, 0] ∧
      (sequentialPostedPrice 1 fun _ => (2 : ℝ)).pay ![2, 2] = ![2, 0] := by
  have h0 : IsFirstAcceptor 1 (fun _ => (2 : ℝ)) ![2, 2] 0 := by
    rw [isFirstAcceptor_one_iff]
    exact ⟨by simp, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  have h1 : ¬ IsFirstAcceptor 1 (fun _ => (2 : ℝ)) ![2, 2] 1 :=
    fun h => absurd (h0.unique h) (by decide)
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩ <;> fin_cases i
  · simpa using sequentialPostedPrice_alloc_of_isFirstAcceptor h0
  · simpa using sequentialPostedPrice_alloc_of_not_isFirstAcceptor h1
  · simpa using sequentialPostedPrice_pay_of_isFirstAcceptor h0
  · simpa using sequentialPostedPrice_pay_of_not_isFirstAcceptor h1

/-- With the order reversed (`Equiv.swap 0 1`: bidder `1` is offered first) the same tie goes
to bidder `1`. -/
example :
    (sequentialPostedPrice (Equiv.swap 0 1) fun _ => (2 : ℝ)).alloc ![2, 2] = ![0, 1] := by
  have h1 : IsFirstAcceptor (Equiv.swap 0 1) (fun _ => (2 : ℝ)) ![2, 2] 1 := by
    refine ⟨by simp, fun j hj => ?_⟩
    fin_cases j <;> simp at hj ⊢
  have h0 : ¬ IsFirstAcceptor (Equiv.swap 0 1) (fun _ => (2 : ℝ)) ![2, 2] 0 :=
    fun h => absurd (h.unique h1) (by decide)
  funext i
  fin_cases i
  · simpa using sequentialPostedPrice_alloc_of_not_isFirstAcceptor h0
  · simpa using sequentialPostedPrice_alloc_of_isFirstAcceptor h1

/-- Both orders collect the anonymous posted-price receipt `2` at the tie. -/
example :
    ∑ i, (sequentialPostedPrice 1 fun _ => (2 : ℝ)).pay ![2, 2] i = 2 ∧
      ∑ i, (sequentialPostedPrice (Equiv.swap 0 1) fun _ => (2 : ℝ)).pay ![2, 2] i = 2 := by
  rw [sum_pay_sequentialPostedPrice_const, sum_pay_sequentialPostedPrice_const,
    ite_eq_left ⟨0, by simp⟩]
  exact ⟨rfl, rfl⟩

/-- A bid just below the common price does not buy: with price `2` and bids `(1, 3/2)` the
item is unsold and the revenue is `0`. -/
example (σ : Equiv.Perm (Fin 2)) :
    ∑ i, (sequentialPostedPrice σ fun _ => (2 : ℝ)).alloc ![1, 3 / 2] i = 0 ∧
      ∑ i, (sequentialPostedPrice σ fun _ => (2 : ℝ)).pay ![1, 3 / 2] i = 0 := by
  have h : ¬ ∃ i : Fin 2, (2 : ℝ) ≤ ![1, 3 / 2] i := by
    rintro ⟨i, hi⟩
    fin_cases i <;> norm_num at hi
  rw [sum_alloc_sequentialPostedPrice_const, sum_pay_sequentialPostedPrice_const,
    ite_eq_right h, ite_eq_right h]
  exact ⟨rfl, rfl⟩

/-- Three bidders, a common price `3`, bids `(1, 4, 3)` and every order: the item is sold,
and the receipt is `3`, the anonymous posted price receipt. -/
example (σ : Equiv.Perm (Fin 3)) :
    ∑ i, (sequentialPostedPrice σ fun _ => (3 : ℝ)).alloc ![1, 4, 3] i = 1 ∧
      ∑ i, (sequentialPostedPrice σ fun _ => (3 : ℝ)).pay ![1, 4, 3] i = 3 := by
  have h : ∃ i : Fin 3, (3 : ℝ) ≤ ![1, 4, 3] i := ⟨1, by norm_num⟩
  rw [sum_alloc_sequentialPostedPrice_const, sum_pay_sequentialPostedPrice_const,
    ite_eq_left h, ite_eq_left h]
  exact ⟨rfl, rfl⟩

/-! ## Unequal prices: the order changes the revenue -/

/-- Prices `(3, 1)` and bids `(4, 2)`: both bidders accept their own price. Offering bidder
`0` first sells to it at `3`. -/
example : ∑ i, (sequentialPostedPrice 1 ![3, 1]).pay ![4, 2] i = 3 := by
  have h0 : IsFirstAcceptor 1 ![3, 1] ![4, 2] 0 :=
    (isFirstAcceptor_one_iff _ _ _).mpr ⟨by norm_num, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  simpa using sum_pay_sequentialPostedPrice_of_isFirstAcceptor 1 h0

/-- The same prices and bids with bidder `1` offered first sell to bidder `1` at `1`. -/
example : ∑ i, (sequentialPostedPrice (Equiv.swap 0 1) ![3, 1]).pay ![4, 2] i = 1 := by
  have h1 : IsFirstAcceptor (Equiv.swap 0 1) ![3, 1] ![4, 2] 1 := by
    refine ⟨by norm_num, fun j hj => ?_⟩
    fin_cases j <;> simp at hj ⊢
  simpa using sum_pay_sequentialPostedPrice_of_isFirstAcceptor _ h1

/-- So with unequal prices the two orders collect different revenue at the same bids,
unlike a common price (`sum_pay_sequentialPostedPrice_const_order`). -/
example :
    ∑ i, (sequentialPostedPrice 1 ![3, 1]).pay ![4, 2] i ≠
      ∑ i, (sequentialPostedPrice (Equiv.swap 0 1) ![3, 1]).pay ![4, 2] i := by
  have h0 : IsFirstAcceptor 1 ![3, 1] ![4, 2] 0 :=
    (isFirstAcceptor_one_iff _ _ _).mpr ⟨by norm_num, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  have h1 : IsFirstAcceptor (Equiv.swap 0 1) ![3, 1] ![4, 2] 1 := by
    refine ⟨by norm_num, fun j hj => ?_⟩
    fin_cases j <;> simp at hj ⊢
  rw [sum_pay_sequentialPostedPrice_of_isFirstAcceptor _ h0,
    sum_pay_sequentialPostedPrice_of_isFirstAcceptor _ h1]
  norm_num

/-- With nonnegative prices every payment is nonnegative, at every bid profile. -/
example (σ : Equiv.Perm (Fin 2)) (b : Fin 2 → ℝ) (i : Fin 2) :
    0 ≤ (sequentialPostedPrice σ ![3, 0]).pay b i :=
  sequentialPostedPrice_pay_nonneg _ _ (fun j => by fin_cases j <;> simp) _ _

/-- A bid above another bidder's price does not buy: prices `(3, 1)`, bids `(2, 1/2)`.
Bidder `0` bids `2 ≥ 1` but its own price is `3`, so nothing is sold in either order. -/
example (σ : Equiv.Perm (Fin 2)) :
    ∑ i, (sequentialPostedPrice σ ![3, 1]).alloc ![2, 1 / 2] i = 0 := by
  have h : ¬ ∃ i : Fin 2, (![3, 1] : Fin 2 → ℝ) i ≤ ![2, 1 / 2] i := by
    rintro ⟨i, hi⟩
    fin_cases i <;> norm_num at hi
  rw [sum_alloc_sequentialPostedPrice, ite_eq_right h]

/-- The general order reduction: the payment in the order `swap 0 1` is the payment of the
renamed position in the identity order. -/
example :
    (sequentialPostedPrice (Equiv.swap 0 1) ![3, 1]).pay ![4, 2] 1 =
      (sequentialPostedPrice 1 (![3, 1] ∘ Equiv.swap 0 1)).pay (![4, 2] ∘ Equiv.swap 0 1) 0 := by
  rw [sequentialPostedPrice_pay_perm]
  simp

/-! ## Boundary cases and negative controls -/

/-- A sole bidder whose bid equals its price buys at equality. -/
example : (sequentialPostedPrice 1 ![5]).alloc ![5] 0 = 1 ∧
    (sequentialPostedPrice 1 ![5]).pay ![5] 0 = 5 := by
  have h : IsFirstAcceptor 1 ![5] ![5] 0 := ⟨le_rfl, fun j hj => absurd hj (by simp)⟩
  exact ⟨sequentialPostedPrice_alloc_of_isFirstAcceptor h,
    by simpa using sequentialPostedPrice_pay_of_isFirstAcceptor h⟩

/-- A bid of `0` against a price of `0` wins the item and pays `0`. -/
example : (sequentialPostedPrice 1 ![0]).alloc ![0] 0 = 1 ∧
    (sequentialPostedPrice 1 ![0]).pay ![0] 0 = 0 := by
  have h : IsFirstAcceptor 1 ![0] ![0] 0 := ⟨le_rfl, fun j hj => absurd hj (by simp)⟩
  exact ⟨sequentialPostedPrice_alloc_of_isFirstAcceptor h,
    by simpa using sequentialPostedPrice_pay_of_isFirstAcceptor h⟩

/-- With no bidders nothing is sold and nothing is paid. -/
example (σ : Equiv.Perm (Fin 0)) (p b : Fin 0 → ℝ) :
    ∑ i, (sequentialPostedPrice σ p).alloc b i = 0 ∧
      ∑ i, (sequentialPostedPrice σ p).pay b i = 0 := by
  simp

/-- A negative price breaks normalization and nonnegative payments: a bid of `0` against the
price `-1` buys and is paid `1`. DSIC and individual rationality survive. -/
example : ¬ (sequentialPostedPrice 1 ![-1]).IsNormalized ∧
    (sequentialPostedPrice 1 ![-1]).pay ![0] 0 < 0 ∧
    (sequentialPostedPrice 1 ![-1]).IsDSIC ∧
    (sequentialPostedPrice 1 ![-1]).IsIndividuallyRational := by
  have h : IsFirstAcceptor 1 ![-1] ![0] 0 :=
    ⟨by norm_num, fun j hj => absurd hj (by simp)⟩
  have hpay : (sequentialPostedPrice 1 ![-1]).pay ![0] 0 = -1 := by
    simpa using sequentialPostedPrice_pay_of_isFirstAcceptor h
  refine ⟨fun hn => ?_, by rw [hpay]; norm_num, sequentialPostedPrice_isDSIC _ _,
    sequentialPostedPrice_isIndividuallyRational _ _⟩
  have h0 := hn 0 ![0] (fun j => by fin_cases j; simp)
  have hupd : Function.update ![(0 : ℝ)] 0 0 = ![0] := by
    funext j
    fin_cases j
    simp
  rw [hupd, hpay] at h0
  norm_num at h0

/-- A bidder who overbids to buy when its value is below its price loses: value `1`, price
`2`, bid `3` gives utility `-1`, truthful bidding gives `0`. -/
example : (sequentialPostedPrice 1 ![2]).utility 0 1 ![3] = -1 ∧
    (sequentialPostedPrice 1 ![2]).utility 0 1 ![1] = 0 := by
  have h3 : IsFirstAcceptor 1 ![2] ![3] 0 := ⟨by norm_num, fun j hj => absurd hj (by simp)⟩
  have h1 : ¬ IsFirstAcceptor 1 ![2] ![1] 0 := fun h => by
    have := h.1
    norm_num at this
  rw [sequentialPostedPrice_utility, sequentialPostedPrice_utility, ite_eq_left h3, ite_eq_right h1]
  norm_num

#print axioms unitVectors_subset_solidSimplex
#print axioms zero_mem_solidSimplex
#print axioms SingleItemPricing.exists_isFirstAcceptor_iff
#print axioms SingleItemPricing.isFirstAcceptor_iff_perm
#print axioms SingleItemPricing.isFirstAcceptor_one_iff
#print axioms SingleItemPricing.sequentialPostedPrice_alloc_mem
#print axioms SingleItemPricing.sequentialPostedPrice
#print axioms SingleItemPricing.sequentialPostedPrice_alloc_perm
#print axioms SingleItemPricing.sequentialPostedPrice_pay_perm
#print axioms SingleItemPricing.sequentialPostedPrice_isDSIC
#print axioms SingleItemPricing.sequentialPostedPrice_isIndividuallyRational
#print axioms SingleItemPricing.sequentialPostedPrice_isNormalized
#print axioms SingleItemPricing.sequentialPostedPrice_pay_nonneg
#print axioms SingleItemPricing.sum_alloc_sequentialPostedPrice
#print axioms SingleItemPricing.sum_alloc_sequentialPostedPrice_const
#print axioms SingleItemPricing.sum_pay_sequentialPostedPrice_const
#print axioms SingleItemPricing.sum_pay_sequentialPostedPrice_const_order


/-- A cyclic order and a bid exactly at the common price yield the same revenue as the
inclusive-threshold rule in the welfare model. -/
example : (∑ i, (sequentialPostedPrice (finRotate 3) (fun _ => 4)).pay ![1, 4, 2] i) =
    SequentialPostedPrice.revenue 4 (Set.Ici 4) ![1, 4, 2] :=
  sum_pay_const_eq_threshold_revenue (finRotate 3) 4 ![1, 4, 2]

example : SequentialPostedPrice.revenue 4 (Set.Ici 4) (![1, 4, 2] : Fin 3 → ℝ) = 4 := by
  classical
  rw [SequentialPostedPrice.revenue_eq, ite_eq_left ⟨1, by norm_num [Set.mem_Ici]⟩]
