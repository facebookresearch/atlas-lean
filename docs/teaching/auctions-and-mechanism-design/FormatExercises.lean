/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.AuctionFormats
import Mathlib.Tactic.NormNum

/-! Exercises 8.1 and 8.3, computed exactly with the actual first-price and all-pay mechanisms,
their utilities and their equilibrium theorems, on the product of three uniform laws on `[0, 1]`.
Bidder `0` has value `3 / 5`; bidders `1` and `2` bid `β(t) = 2 t / 3` (the first-price
equilibrium bid for three bidders) or, in the all-pay auction, `β_AP(t) = 2 t ^ 3 / 3`. -/

open MeasureTheory ProbabilityTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism

namespace AtlasTeaching.Auctions.FormatExercises

/-- Three independent values uniform on `[0, 1]`: the coordinates of a product law. -/
noncomputable def draws : Measure (Fin 3 → ℝ) :=
  Measure.pi fun _ : Fin 3 => volume.restrict (Set.Icc (0 : ℝ) 1)

private theorem unit_isProbabilityMeasure :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

private theorem coord_measurable (j : Fin 3) : Measurable fun b : Fin 3 → ℝ => b j :=
  measurable_pi_apply j

private theorem coord_indep : iIndepFun (fun (j : Fin 3) (b : Fin 3 → ℝ) => b j) draws := by
  have := unit_isProbabilityMeasure
  exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

private theorem coord_law (j : Fin 3) :
    draws.map (fun b => b j) = volume.restrict (Set.Icc 0 1) := by
  have := unit_isProbabilityMeasure
  exact (measurePreserving_eval (fun _ : Fin 3 => volume.restrict (Set.Icc (0 : ℝ) 1)) j).map_eq

/-- The opponents' bid function of Exercise 8.1 is the three-bidder equilibrium bid. -/
theorem firstPriceUniformBid_three (t : ℝ) : firstPriceUniformBid 3 t = 2 / 3 * t := by
  norm_num [firstPriceUniformBid]

/-! ## Exercise 8.1 -/

/-- A bid `z ∈ [0, 2 / 3]` wins with probability `(3 z / 2) ^ 2`. -/
theorem winProb_of_le {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 2 / 3) :
    draws.real {b | vickreyWinner
      (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 z) = 0} = (3 / 2 * z) ^ 2 := by
  have hy : 3 / 2 * z ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hzy : firstPriceUniformBid 3 (3 / 2 * z) = z := by
    rw [firstPriceUniformBid_three]
    ring
  have h := measureReal_vickreyWinner_update_eq_pow coord_measurable coord_indep coord_law
    ((strictMono_firstPriceUniformBid (n := 3) (by norm_num)).strictMonoOn _) 0 hy
  rw [hzy] at h
  simpa using h

/-- A bid above `2 / 3` wins surely: every opponent bids at most `2 / 3`. -/
theorem winProb_of_gt {z : ℝ} (hz : 2 / 3 < z) :
    draws.real {b | vickreyWinner
      (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 z) = 0} = 1 := by
  have := coord_indep.isProbabilityMeasure
  have hW := measurableSet_vickreyWinner_update_eq (continuous_firstPriceUniformBid 3).measurable
    coord_measurable 0 z
  have hae : ∀ᵐ b ∂draws, ∀ j, b j ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro j
    have h1 : ∀ᵐ x ∂(draws.map (fun b => b j)), x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [coord_law j]
      exact ae_restrict_mem measurableSet_Icc
    exact ae_of_ae_map (coord_measurable j).aemeasurable h1
  have hwin : ∀ᵐ b ∂draws,
      vickreyWinner (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 z) = 0 := by
    filter_upwards [hae] with b hb
    apply vickreyWinner_eq_of_forall_lt
    intro j hj
    rw [Function.update_self, Function.update_of_ne hj, firstPriceUniformBid_three]
    have := (hb j).2
    linarith
  rw [measureReal_def, (ae_iff_measure_eq hW.nullMeasurableSet).1 hwin, measure_univ,
    ENNReal.toReal_one]

/-- The expected utility of a bid `z ∈ [0, 2 / 3]` is `(3 z / 2) ^ 2 (3 / 5 - z)`. -/
theorem utility_of_le {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 2 / 3) :
    ∫ b, (firstPrice 3).utility 0 (3 / 5)
      (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 z) ∂draws =
        (3 / 2 * z) ^ 2 * (3 / 5 - z) := by
  rw [integral_firstPrice_utility_update (continuous_firstPriceUniformBid 3).measurable
    coord_measurable, winProb_of_le hz hz']

/-- **Overbidding.** A bid above `2 / 3` wins surely, yet its expected utility `3 / 5 - z` is
negative: winning surely is not profitable. -/
theorem overbid {z : ℝ} (hz : 2 / 3 < z) :
    draws.real {b | vickreyWinner
      (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 z) = 0} = 1 ∧
    ∫ b, (firstPrice 3).utility 0 (3 / 5)
      (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 z) ∂draws = 3 / 5 - z ∧
    ∫ b, (firstPrice 3).utility 0 (3 / 5)
      (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 z) ∂draws < 0 := by
  have hu : ∫ b, (firstPrice 3).utility 0 (3 / 5)
      (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 z) ∂draws = 3 / 5 - z := by
    rw [integral_firstPrice_utility_update (continuous_firstPriceUniformBid 3).measurable
      coord_measurable, winProb_of_gt hz, one_mul]
  exact ⟨winProb_of_gt hz, hu, by rw [hu]; linarith⟩

/-- The bid `0` wins with probability `0` and earns `0`. -/
theorem zeroBid :
    draws.real {b | vickreyWinner
      (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 0) = 0} = 0 ∧
    ∫ b, (firstPrice 3).utility 0 (3 / 5)
      (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 0) ∂draws = 0 := by
  refine ⟨by rw [winProb_of_le le_rfl (by norm_num)]; norm_num, ?_⟩
  rw [utility_of_le le_rfl (by norm_num)]
  norm_num

/-- **The best bid.** Bidding `2 / 5 = β(3 / 5)` earns `9 / 125 = (3 / 5) ^ 3 / 3`, and no
nonnegative bid, in the range `[0, 2 / 3]` or above it, earns more. -/
theorem bestBid :
    ∫ b, (firstPrice 3).utility 0 (3 / 5)
      (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 (2 / 5)) ∂draws = 9 / 125 ∧
    ∀ z : ℝ, 0 ≤ z →
      ∫ b, (firstPrice 3).utility 0 (3 / 5)
        (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 z) ∂draws ≤ 9 / 125 := by
  have h25 : firstPriceUniformBid 3 (3 / 5) = 2 / 5 := by
    rw [firstPriceUniformBid_three]
    norm_num
  have heq := integral_firstPrice_utility_equilibrium (by norm_num) coord_measurable coord_indep
    coord_law 0 (v := 3 / 5) ⟨by norm_num, by norm_num⟩
  rw [h25] at heq
  have hval : ∫ b, (firstPrice 3).utility 0 (3 / 5)
      (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 (2 / 5)) ∂draws = 9 / 125 := by
    rw [heq]
    norm_num
  refine ⟨hval, fun z hz => ?_⟩
  have h := firstPrice_bayesNash_uniform (by norm_num) coord_measurable coord_indep coord_law 0
    (v := 3 / 5) ⟨by norm_num, by norm_num⟩ hz
  rw [h25, hval] at h
  exact h

/-! ## Exercise 8.3 -/

/-- **(a) The zero bid in the all-pay auction.** Against `β_AP`, the bid `0` wins with
probability `0`, costs `0` and earns `0`, at most the equilibrium utility `9 / 125`; the
all-pay equilibrium theorem applies at `z = 0`. -/
theorem allPay_zeroBid :
    ∫ b, (allPay 3).utility 0 (3 / 5)
      (Function.update (fun j => allPayUniformBid 3 (b j)) 0 0) ∂draws = 0 ∧
    ∫ b, (allPay 3).utility 0 (3 / 5)
      (Function.update (fun j => allPayUniformBid 3 (b j)) 0 (allPayUniformBid 3 (3 / 5)))
        ∂draws = 9 / 125 ∧
    ∫ b, (allPay 3).utility 0 (3 / 5)
      (Function.update (fun j => allPayUniformBid 3 (b j)) 0 0) ∂draws ≤
    ∫ b, (allPay 3).utility 0 (3 / 5)
      (Function.update (fun j => allPayUniformBid 3 (b j)) 0 (allPayUniformBid 3 (3 / 5)))
        ∂draws := by
  have h0 : allPayUniformBid 3 0 = 0 := by norm_num [allPayUniformBid]
  have hz := integral_allPay_utility_uniformBid (by norm_num) coord_measurable coord_indep
    coord_law 0 (3 / 5) (y := 0) ⟨le_rfl, zero_le_one⟩
  rw [h0] at hz
  have he := integral_allPay_utility_equilibrium (by norm_num) coord_measurable coord_indep
    coord_law 0 (v := 3 / 5) ⟨by norm_num, by norm_num⟩
  refine ⟨by rw [hz]; norm_num, by rw [he]; norm_num, ?_⟩
  exact allPay_bayesNash_uniform (by norm_num) coord_measurable coord_indep coord_law 0
    ⟨by norm_num, by norm_num⟩ le_rfl

/-- **(b) Distributional ties are null.** An opponent's first-price bid equals the best bid
`2 / 5` with probability `0`. -/
theorem tie_null : draws.real {b | firstPriceUniformBid 3 (b 1) = 2 / 5} = 0 :=
  measureReal_comp_eq_uniform (coord_measurable 1) (coord_law 1)
    (strictMono_firstPriceUniformBid (n := 3) (by norm_num)).injective.injOn _

/-- **(b) A realized tie is broken by the least index.** At the bids `(2 / 5, 2 / 5, 0)` bidder
`0` wins and, with value `3 / 5`, earns `1 / 5`, while bidder `1`, with the same bid and value,
earns `0`. -/
theorem realized_tie :
    vickreyWinner (![2 / 5, 2 / 5, 0] : Fin 3 → ℝ) = 0 ∧
    (firstPrice 3).utility 0 (3 / 5) ![2 / 5, 2 / 5, 0] = 1 / 5 ∧
    (firstPrice 3).utility 1 (3 / 5) ![2 / 5, 2 / 5, 0] = 0 := by
  have hw : vickreyWinner (![2 / 5, 2 / 5, 0] : Fin 3 → ℝ) = 0 :=
    (vickreyWinner_eq_iff _ _).2
      ⟨fun j => by fin_cases j <;> norm_num, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  refine ⟨hw, ?_, ?_⟩
  · rw [firstPrice_utility_eq, hw]
    norm_num
  · rw [firstPrice_utility_eq, hw]
    norm_num

/-- **(c) Bids above the range.** Every bid above `(n - 1) / n = 2 / 3` earns less than the
bid `2 / 3`, which also wins surely, and less than the best bid. -/
theorem aboveRange {z : ℝ} (hz : 2 / 3 < z) :
    ∫ b, (firstPrice 3).utility 0 (3 / 5)
      (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 z) ∂draws <
    ∫ b, (firstPrice 3).utility 0 (3 / 5)
      (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 (2 / 3)) ∂draws ∧
    ∫ b, (firstPrice 3).utility 0 (3 / 5)
      (Function.update (fun j => firstPriceUniformBid 3 (b j)) 0 (2 / 3)) ∂draws < 9 / 125 := by
  rw [(overbid hz).2.1, utility_of_le (by norm_num) le_rfl]
  constructor <;> norm_num
  linarith

/-- **(d) Negative bids are not legal.** A profile with the bid `-1` is not a nonnegative bid
profile, so the mechanisms' feasibility guarantee and the hypothesis `0 ≤ z` of both equilibrium
theorems exclude it. The exclusion is by the legal bid space, not by optimality: in the all-pay
auction the bid `-1` would earn at least `1`, more than the equilibrium utility `9 / 125`. -/
theorem negativeBid_not_legal (b : Fin 3 → ℝ) :
    ¬ (∀ j, 0 ≤ Function.update (fun j => allPayUniformBid 3 (b j)) (0 : Fin 3) (-1) j) ∧
    ¬ (0 : ℝ) ≤ -1 ∧
    ∫ b, (allPay 3).utility 0 (3 / 5)
      (Function.update (fun j => allPayUniformBid 3 (b j)) 0 (allPayUniformBid 3 (3 / 5)))
        ∂draws <
    ∫ b, (allPay 3).utility 0 (3 / 5)
      (Function.update (fun j => allPayUniformBid 3 (b j)) 0 (-1)) ∂draws := by
  have := coord_indep.isProbabilityMeasure
  refine ⟨fun h => by have := h 0; rw [Function.update_self] at this; norm_num at this,
    by norm_num, ?_⟩
  rw [integral_allPay_utility_equilibrium (by norm_num) coord_measurable coord_indep coord_law 0
      ⟨by norm_num, by norm_num⟩,
    integral_allPay_utility_update (continuous_allPayUniformBid 3).measurable coord_measurable]
  have hP : 0 ≤ draws.real {b | vickreyWinner
      (Function.update (fun j => allPayUniformBid 3 (b j)) 0 (-1)) = 0} := measureReal_nonneg
  nlinarith

end AtlasTeaching.Auctions.FormatExercises
