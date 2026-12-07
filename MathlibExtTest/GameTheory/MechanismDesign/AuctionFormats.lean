/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AuctionFormats

/-! # Tests for auction formats with uniform values

Checked worked cases and boundary cases for `MathlibExt.GameTheory.MechanismDesign.AuctionFormats`:
three-bidder Vickrey receipts, receipts of the three formats for two and three bidders, realized
receipts that differ at one profile, a losing all-pay bid versus a losing first-price bid, a tie
under the least-index rule, null distributional ties, zero bids, and an out-of-range all-pay bid.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism

namespace AuctionFormatsTest

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ## Three bidders without reserve -/

/-- The expected Vickrey price of three independent uniform values is `1 / 2`. -/
example {X : Fin 3 → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    ∫ ω, vickreyPrice (fun j => X j ω) ∂μ = 1 / 2 :=
  integral_vickreyPrice_three_uniform hX hind hlaw

/-- The hypotheses are satisfiable: the coordinates of the product of three uniform laws on
`[0, 1]` are independent uniform values, and their expected Vickrey price is `1 / 2`. -/
example : ∫ ω, vickreyPrice (fun j : Fin 3 => ω j)
    ∂(Measure.pi fun _ : Fin 3 => volume.restrict (Set.Icc (0 : ℝ) 1)) = 1 / 2 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hind : iIndepFun (fun (j : Fin 3) (ω : Fin 3 → ℝ) => ω j)
      (Measure.pi fun _ : Fin 3 => volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hlaw : ∀ j : Fin 3,
      (Measure.pi fun _ : Fin 3 => volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun ω => ω j) =
        volume.restrict (Set.Icc 0 1) := fun j =>
    (measurePreserving_eval (fun _ : Fin 3 => volume.restrict (Set.Icc (0 : ℝ) 1)) j).map_eq
  exact integral_vickreyPrice_three_uniform (fun j => measurable_pi_apply j) hind hlaw

/-- Its distribution function at `1 / 2` is the binomial tail `C(3, 2) / 8 + C(3, 3) / 8`. -/
example {X : Fin 3 → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    μ.real {ω | vickreyPrice (fun j => X j ω) ≤ 1 / 2} = 1 / 2 := by
  rw [measureReal_vickreyPrice_le_uniform (by norm_num) hX hind hlaw ⟨by norm_num, by norm_num⟩]
  simp only [binomTail, show Finset.Icc (3 - 1) 3 = ({2, 3} : Finset ℕ) by decide]
  norm_num [Nat.choose]

/-! ## Expected receipts: `(n - 1) / (n + 1)` in every format -/

section Receipts

/-- Two bidders: all three formats collect `1 / 3` in expectation. -/
example {X : Fin 2 → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    ∫ ω, ∑ i, (vickrey 2).pay (fun j => X j ω) i ∂μ = 1 / 3 ∧
      ∫ ω, ∑ i, (firstPrice 2).pay (fun j => firstPriceUniformBid 2 (X j ω)) i ∂μ = 1 / 3 ∧
      ∫ ω, ∑ i, (allPay 2).pay (fun j => allPayUniformBid 2 (X j ω)) i ∂μ = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_vickrey_revenue_uniform le_rfl hX hind hlaw]
    norm_num
  · rw [integral_firstPrice_revenue_uniform le_rfl hX hind hlaw]
    norm_num
  · rw [integral_allPay_revenue_uniform le_rfl hX hlaw]
    norm_num

/-- Three bidders: all three formats collect `1 / 2` in expectation. -/
example {X : Fin 3 → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    ∫ ω, ∑ i, (vickrey 3).pay (fun j => X j ω) i ∂μ = 1 / 2 ∧
      ∫ ω, ∑ i, (firstPrice 3).pay (fun j => firstPriceUniformBid 3 (X j ω)) i ∂μ = 1 / 2 ∧
      ∫ ω, ∑ i, (allPay 3).pay (fun j => allPayUniformBid 3 (X j ω)) i ∂μ = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_vickrey_revenue_uniform (by norm_num) hX hind hlaw]
    norm_num
  · rw [integral_firstPrice_revenue_uniform (by norm_num) hX hind hlaw]
    norm_num
  · rw [integral_allPay_revenue_uniform (by norm_num) hX hlaw]
    norm_num

end Receipts

/-! ## Realized receipts differ at one profile

Values `(1 / 4, 1)` with two bidders: Vickrey collects `1 / 4`, first price `1 / 2` and all-pay
`17 / 32`, although all three collect `1 / 3` in expectation. -/

/-- The value profile `(1 / 4, 1)`. -/
noncomputable def vals : Fin 2 → ℝ := ![1 / 4, 1]

theorem winner_of_increasing {β : ℝ → ℝ} (hβ : β (1 / 4) < β 1) :
    vickreyWinner (fun j => β (vals j)) = 1 := by
  apply vickreyWinner_eq_of_forall_lt
  intro j hj
  fin_cases j
  · simpa [vals] using hβ
  · exact absurd rfl hj

example : ∑ i, (vickrey 2).pay vals i = 1 / 4 := by
  rw [sum_vickrey_pay]
  have hw : vickreyWinner vals = 1 := winner_of_increasing (β := id) (by norm_num)
  apply le_antisymm
  · rw [vickreyPrice_le_iff le_rfl, hw]
    intro j hj
    fin_cases j
    · simp [vals]
    · exact absurd rfl hj
  · have h := (vickreyPrice_le_iff le_rfl vals _).1 le_rfl 0 (by rw [hw]; decide)
    simpa [vals] using h

example : ∑ i, (firstPrice 2).pay (fun j => firstPriceUniformBid 2 (vals j)) i = 1 / 2 := by
  rw [sum_firstPrice_pay, winner_of_increasing (by norm_num [firstPriceUniformBid])]
  norm_num [vals, firstPriceUniformBid]

example : ∑ i, (allPay 2).pay (fun j => allPayUniformBid 2 (vals j)) i = 17 / 32 := by
  rw [sum_allPay_pay, Fin.sum_univ_two]
  norm_num [vals, allPayUniformBid]

/-! ## A losing all-pay bid versus a losing first-price bid

At `(1 / 4, 1)` bidder `0` bids its equilibrium bid and loses in both formats. In first price
it gets `0`; in all-pay it still pays its bid `1 / 32` (ex-post utility `-1 / 32`), while its
interim equilibrium utility is `(1 / 4) ^ 2 / 2 = 1 / 32 ≥ 0`. -/

example : (firstPrice 2).utility 0 (1 / 4) (fun j => firstPriceUniformBid 2 (vals j)) = 0 := by
  rw [firstPrice_utility_eq, winner_of_increasing (by norm_num [firstPriceUniformBid])]
  rfl

example : (allPay 2).utility 0 (1 / 4) (fun j => allPayUniformBid 2 (vals j)) = -1 / 32 := by
  rw [allPay_utility_eq, winner_of_increasing (by norm_num [allPayUniformBid])]
  norm_num [vals, allPayUniformBid]

example {X : Fin 2 → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    ∫ ω, (allPay 2).utility 0 (1 / 4)
        (Function.update (fun j => allPayUniformBid 2 (X j ω)) 0 (allPayUniformBid 2 (1 / 4)))
        ∂μ = 1 / 32 := by
  rw [integral_allPay_utility_equilibrium le_rfl hX hind hlaw 0 ⟨by norm_num, by norm_num⟩]
  norm_num

/-! ## Ties -/

/-- Equal bids `(1 / 2, 1 / 2)`: the least-index rule gives the item to bidder `0`, so with the
same value `1` bidder `0` gets `1 / 2` and bidder `1` gets `0`. -/
example : (firstPrice 2).utility 0 1 ![1 / 2, 1 / 2] = 1 / 2 ∧
    (firstPrice 2).utility 1 1 ![1 / 2, 1 / 2] = 0 := by
  have hw : vickreyWinner (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 0 :=
    (vickreyWinner_eq_iff _ _).2
      ⟨fun j => by fin_cases j <;> simp, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  rw [firstPrice_utility_eq, firstPrice_utility_eq, hw]
  norm_num

/-- Distributional ties are null: an opponent's equilibrium first-price bid equals any given bid
with probability zero. -/
example {X : Fin 2 → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    μ.real {ω | firstPriceUniformBid 2 (X 1 ω) = 1 / 4} = 0 :=
  measureReal_comp_eq_uniform (hX 1) (hlaw 1)
    (strictMono_firstPriceUniformBid le_rfl).injective.injOn _

/-- The interim win probability does not depend on the bidder's index, so the least-index
tie-break is invisible in expectation: bidders `0` and `2` of three, bidding `β_FP(1 / 2)`,
both win with probability `1 / 4`. -/
example {X : Fin 3 → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    μ.real {ω | vickreyWinner (Function.update (fun j => firstPriceUniformBid 3 (X j ω)) 0
        (firstPriceUniformBid 3 (1 / 2))) = 0} = 1 / 4 ∧
      μ.real {ω | vickreyWinner (Function.update (fun j => firstPriceUniformBid 3 (X j ω)) 2
        (firstPriceUniformBid 3 (1 / 2))) = 2} = 1 / 4 := by
  have hβ := (strictMono_firstPriceUniformBid (n := 3) (by norm_num)).strictMonoOn
    (Set.Icc 0 1)
  constructor
  · rw [measureReal_vickreyWinner_update_eq_pow hX hind hlaw hβ 0 ⟨by norm_num, by norm_num⟩]
    norm_num
  · rw [measureReal_vickreyWinner_update_eq_pow hX hind hlaw hβ 2 ⟨by norm_num, by norm_num⟩]
    norm_num

/-! ## Zero bids and out-of-range bids -/

/-- Both equilibrium theorems cover bids above the equilibrium range `[0, 1 / 2]` of two
bidders, here the bid `1` with value `1`, and the zero bid, here with value `1 / 2`. -/
example {X : Fin 2 → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    (∫ ω, (firstPrice 2).utility 0 1
        (Function.update (fun j => firstPriceUniformBid 2 (X j ω)) 0 1) ∂μ ≤
      ∫ ω, (firstPrice 2).utility 0 1
        (Function.update (fun j => firstPriceUniformBid 2 (X j ω)) 0 (firstPriceUniformBid 2 1))
        ∂μ) ∧
    (∫ ω, (allPay 2).utility 0 1
        (Function.update (fun j => allPayUniformBid 2 (X j ω)) 0 1) ∂μ ≤
      ∫ ω, (allPay 2).utility 0 1
        (Function.update (fun j => allPayUniformBid 2 (X j ω)) 0 (allPayUniformBid 2 1)) ∂μ) ∧
    (∫ ω, (firstPrice 2).utility 1 (1 / 2)
        (Function.update (fun j => firstPriceUniformBid 2 (X j ω)) 1 0) ∂μ ≤
      ∫ ω, (firstPrice 2).utility 1 (1 / 2)
        (Function.update (fun j => firstPriceUniformBid 2 (X j ω)) 1
          (firstPriceUniformBid 2 (1 / 2))) ∂μ) ∧
    (∫ ω, (allPay 2).utility 1 (1 / 2)
        (Function.update (fun j => allPayUniformBid 2 (X j ω)) 1 0) ∂μ ≤
      ∫ ω, (allPay 2).utility 1 (1 / 2)
        (Function.update (fun j => allPayUniformBid 2 (X j ω)) 1 (allPayUniformBid 2 (1 / 2)))
        ∂μ) :=
  ⟨firstPrice_bayesNash_uniform le_rfl hX hind hlaw 0 ⟨zero_le_one, le_rfl⟩ zero_le_one,
    allPay_bayesNash_uniform le_rfl hX hind hlaw 0 ⟨zero_le_one, le_rfl⟩ zero_le_one,
    firstPrice_bayesNash_uniform le_rfl hX hind hlaw 1 ⟨by norm_num, by norm_num⟩ le_rfl,
    allPay_bayesNash_uniform le_rfl hX hind hlaw 1 ⟨by norm_num, by norm_num⟩ le_rfl⟩

/-- A zero bid wins with probability zero against two opponents, and a zero value earns zero
in the first-price equilibrium. -/
example {X : Fin 3 → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    μ.real {ω | vickreyWinner (Function.update (fun j => firstPriceUniformBid 3 (X j ω)) 1
        (firstPriceUniformBid 3 0)) = 1} = 0 ∧
      ∫ ω, (firstPrice 3).utility 1 0
        (Function.update (fun j => firstPriceUniformBid 3 (X j ω)) 1 (firstPriceUniformBid 3 0))
        ∂μ = 0 := by
  constructor
  · rw [measureReal_vickreyWinner_update_eq_pow hX hind hlaw
      ((strictMono_firstPriceUniformBid (by norm_num)).strictMonoOn _) 1
      ⟨le_rfl, zero_le_one⟩]
    norm_num
  · rw [integral_firstPrice_utility_equilibrium (by norm_num) hX hind hlaw 1
      ⟨le_rfl, zero_le_one⟩]
    norm_num

/-- Bids are restricted to `z ≥ 0`: if a negative all-pay bid were allowed, bidding `-1` (being
paid `1`) would beat the equilibrium bid for every value in `[0, 1]`. -/
example {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) (i : Fin n) {v : ℝ}
    (hv : v ∈ Set.Icc 0 1) :
    ∫ ω, (allPay n).utility i v
        (Function.update (fun j => allPayUniformBid n (X j ω)) i (allPayUniformBid n v)) ∂μ <
      ∫ ω, (allPay n).utility i v (Function.update (fun j => allPayUniformBid n (X j ω)) i (-1))
        ∂μ := by
  have := hind.isProbabilityMeasure
  rw [integral_allPay_utility_equilibrium hn hX hind hlaw i hv,
    integral_allPay_utility_update (continuous_allPayUniformBid n).measurable hX]
  have hP : 0 ≤ μ.real {ω | vickreyWinner
      (Function.update (fun j => allPayUniformBid n (X j ω)) i (-1)) = i} := measureReal_nonneg
  have h1 : v ^ n ≤ 1 := pow_le_one₀ hv.1 hv.2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : v ^ n / n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have h3 : 0 ≤ μ.real {ω | vickreyWinner
      (Function.update (fun j => allPayUniformBid n (X j ω)) i (-1)) = i} * v :=
    mul_nonneg hP hv.1
  linarith

/-- An above-range first-price bid: with value `1` and two bidders, bidding `1` (above the
equilibrium range `[0, 1 / 2]`) earns at most `0`, below the equilibrium utility `1 / 2`. -/
example {X : Fin 2 → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    ∫ ω, (firstPrice 2).utility 0 1 (Function.update (fun j => firstPriceUniformBid 2 (X j ω)) 0 1)
        ∂μ = 0 ∧
      ∫ ω, (firstPrice 2).utility 0 1
        (Function.update (fun j => firstPriceUniformBid 2 (X j ω)) 0 (firstPriceUniformBid 2 1))
        ∂μ = 1 / 2 := by
  constructor
  · rw [integral_firstPrice_utility_update (continuous_firstPriceUniformBid 2).measurable hX]
    ring
  · rw [integral_firstPrice_utility_equilibrium le_rfl hX hind hlaw 0 ⟨zero_le_one, le_rfl⟩]
    norm_num

end AuctionFormatsTest
