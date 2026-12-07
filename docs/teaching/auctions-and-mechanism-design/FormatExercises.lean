/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.AuctionFormats
import Mathlib.Tactic.NormNum

/-! Exercises 7.2, 8.1, 8.2 and 8.3, computed exactly with the actual second-price, first-price
and all-pay mechanisms, their allocations, payments and utilities, and their equilibrium
theorems, on products of uniform laws on `[0, 1]`.

* Exercises 8.1 and 8.3: three bidders. Bidder `0` has value `3 / 5`; bidders `1` and `2` bid
  `β(t) = 2 t / 3` (the first-price equilibrium bid for three bidders) or, in the all-pay
  auction, `β_AP(t) = 2 t ^ 3 / 3`.
* Exercise 7.2: two bidders. For every value `t ∈ [0, 1]`, including `t = 0`, and either bidder,
  the interim allocation is `t` and the interim payment is `t ^ 2 / 2` in the truthful
  second-price auction and in the first-price and all-pay equilibria. Bidder `0` wins exactly
  when the other value is at most `t` and bidder `1` exactly when it is below `t` (least-index
  tie-break); the two events differ by a tie, which has probability zero.
* Exercise 8.2: two bidders at the values `(1 / 4, 1)`, the second bidding its equilibrium bid
  `1 / 2` in both formats. -/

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

/-! ## Exercise 7.2: interim allocations and payments for two uniform bidders -/

/-- Two independent values uniform on `[0, 1]`. -/
noncomputable def draws₂ : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 => volume.restrict (Set.Icc (0 : ℝ) 1)

private theorem coord₂_measurable (j : Fin 2) : Measurable fun b : Fin 2 → ℝ => b j :=
  measurable_pi_apply j

private theorem coord₂_indep : iIndepFun (fun (j : Fin 2) (b : Fin 2 → ℝ) => b j) draws₂ := by
  have := unit_isProbabilityMeasure
  exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

private theorem coord₂_law (j : Fin 2) :
    draws₂.map (fun b => b j) = volume.restrict (Set.Icc 0 1) := by
  have := unit_isProbabilityMeasure
  exact (measurePreserving_eval (fun _ : Fin 2 => volume.restrict (Set.Icc (0 : ℝ) 1)) j).map_eq

private theorem draws₂_isProbabilityMeasure : IsProbabilityMeasure draws₂ :=
  coord₂_indep.isProbabilityMeasure

/-- The expected allocation `Pi.single (winner) 1` of bidder `i` is its win probability. -/
private theorem integral_single_one {β : ℝ → ℝ} (hβ : Measurable β) (i : Fin 2) (z : ℝ) :
    ∫ b, (Pi.single (vickreyWinner (Function.update (fun j => β (b j)) i z)) (1 : ℝ) :
      Fin 2 → ℝ) i ∂draws₂ =
        draws₂.real {b | vickreyWinner (Function.update (fun j => β (b j)) i z) = i} := by
  have hW := measurableSet_vickreyWinner_update_eq hβ coord₂_measurable i z
  rw [← mul_one (draws₂.real _), ← smul_eq_mul, ← integral_indicator_const _ hW]
  congr 1
  funext b
  by_cases h : vickreyWinner (Function.update (fun j => β (b j)) i z) = i
  · rw [Set.indicator_of_mem (show b ∈ _ from h), h, Pi.single_eq_same]
  · rw [Set.indicator_of_notMem (show b ∉ _ from h), Pi.single_eq_of_ne (Ne.symm h)]

/-- **Interim allocations.** For a value `t ∈ [0, 1]`, bidder `i` of two wins with probability
`t` in the truthful second-price auction and in the first-price and all-pay equilibria. -/
theorem interimAlloc_two {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    ∫ b, (vickrey 2).alloc (Function.update b i t) i ∂draws₂ = t ∧
    ∫ b, (firstPrice 2).alloc
      (Function.update (fun j => firstPriceUniformBid 2 (b j)) i (firstPriceUniformBid 2 t)) i
        ∂draws₂ = t ∧
    ∫ b, (allPay 2).alloc
      (Function.update (fun j => allPayUniformBid 2 (b j)) i (allPayUniformBid 2 t)) i
        ∂draws₂ = t := by
  have hp : ∀ {β : ℝ → ℝ}, Measurable β → StrictMonoOn β (Set.Icc 0 1) →
      ∫ b, (Pi.single (vickreyWinner (Function.update (fun j => β (b j)) i (β t))) (1 : ℝ) :
        Fin 2 → ℝ) i ∂draws₂ = t := by
    intro β hβm hβ
    rw [integral_single_one hβm, measureReal_vickreyWinner_update_eq_pow coord₂_measurable
      coord₂_indep coord₂_law hβ i ht]
    simp
  refine ⟨?_, hp (continuous_firstPriceUniformBid 2).measurable
      ((strictMono_firstPriceUniformBid le_rfl).strictMonoOn _),
    hp (continuous_allPayUniformBid 2).measurable (strictMonoOn_allPayUniformBid le_rfl)⟩
  exact hp (β := id) measurable_id strictMonoOn_id

/-- The two-bidder second-price payment of bidder `0`: the other bid, when it is at most bidder
`0`'s bid `t` (bidder `0` wins ties), and `0` otherwise. -/
private theorem vickrey_pay_zero (b : Fin 2 → ℝ) (t : ℝ) :
    (vickrey 2).pay (Function.update b 0 t) 0 = {b : Fin 2 → ℝ | b 1 ≤ t}.indicator (· 1) b := by
  change (Pi.single (vickreyWinner (Function.update b 0 t))
    (vickreyPrice (Function.update b 0 t)) : Fin 2 → ℝ) 0 = _
  have hw : vickreyWinner (Function.update b 0 t) = 0 ↔ b 1 ≤ t := by
    rw [vickreyWinner_eq_iff]
    constructor
    · rintro ⟨h, -⟩
      simpa using h 1
    · intro h
      refine ⟨fun j => ?_, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
      fin_cases j
      · simp
      · simpa using h
  by_cases h : b 1 ≤ t
  · have hw' := hw.2 h
    rw [hw', Pi.single_eq_same, Set.indicator_of_mem (show b ∈ {b : Fin 2 → ℝ | b 1 ≤ t} from h)]
    apply le_antisymm
    · rw [vickreyPrice_le_iff le_rfl, hw']
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · simp
    · have := (vickreyPrice_le_iff le_rfl (Function.update b 0 t) _).1 le_rfl 1
        (by rw [hw']; decide)
      simpa using this
  · rw [Pi.single_eq_of_ne (fun e => h (hw.1 e.symm)),
      Set.indicator_of_notMem (show b ∉ {b : Fin 2 → ℝ | b 1 ≤ t} from h)]

/-- The two-bidder second-price payment of bidder `1`: the other bid, when it is below bidder
`1`'s bid `t` (bidder `1` loses ties), and `0` otherwise. -/
private theorem vickrey_pay_one (b : Fin 2 → ℝ) (t : ℝ) :
    (vickrey 2).pay (Function.update b 1 t) 1 = {b : Fin 2 → ℝ | b 0 < t}.indicator (· 0) b := by
  change (Pi.single (vickreyWinner (Function.update b 1 t))
    (vickreyPrice (Function.update b 1 t)) : Fin 2 → ℝ) 1 = _
  have hw : vickreyWinner (Function.update b 1 t) = 1 ↔ b 0 < t := by
    rw [vickreyWinner_eq_iff]
    constructor
    · rintro ⟨-, h⟩
      simpa using h 0 (by decide)
    · intro h
      refine ⟨fun j => ?_, fun j hj => ?_⟩
      · fin_cases j
        · simpa using h.le
        · simp
      · fin_cases j
        · simpa using h
        · exact absurd hj (lt_irrefl _)
  by_cases h : b 0 < t
  · have hw' := hw.2 h
    rw [hw', Pi.single_eq_same, Set.indicator_of_mem (show b ∈ {b : Fin 2 → ℝ | b 0 < t} from h)]
    apply le_antisymm
    · rw [vickreyPrice_le_iff le_rfl, hw']
      intro j hj
      fin_cases j
      · simp
      · exact absurd rfl hj
    · have := (vickreyPrice_le_iff le_rfl (Function.update b 1 t) _).1 le_rfl 0
        (by rw [hw']; decide)
      simpa using this
  · rw [Pi.single_eq_of_ne (fun e => h (hw.1 e.symm)),
      Set.indicator_of_notMem (show b ∉ {b : Fin 2 → ℝ | b 0 < t} from h)]

/-- `∫ x 1{x ∈ S}` over the uniform law, for `S ∩ [0, 1]` equal to `[0, t]` up to an endpoint. -/
private theorem integral_coord_indicator {S : Set ℝ} (hS : MeasurableSet S) (j : Fin 2) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hSt : S ∩ Set.Icc 0 1 = Set.Icc 0 t ∨
      S ∩ Set.Icc 0 1 = Set.Ico 0 t) :
    ∫ b, S.indicator id (b j) ∂draws₂ = t ^ 2 / 2 := by
  have h := integral_map (μ := draws₂) (coord₂_measurable j).aemeasurable (f := S.indicator id)
    (measurable_id.indicator hS).aestronglyMeasurable
  rw [coord₂_law j] at h
  rw [← h, integral_indicator hS, Measure.restrict_restrict hS]
  have hIcc : ∫ x in Set.Icc 0 t, id x = t ^ 2 / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
    simp
  rcases hSt with e | e
  · rw [e, hIcc]
  · rw [e, ← integral_Icc_eq_integral_Ico, hIcc]

private theorem interimPay_vickrey_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ b, (vickrey 2).pay (Function.update b 0 t) 0 ∂draws₂ = t ^ 2 / 2 := by
  simp_rw [vickrey_pay_zero]
  have e : ∀ b : Fin 2 → ℝ, {b : Fin 2 → ℝ | b 1 ≤ t}.indicator (· 1) b =
      (Set.Iic t).indicator id (b 1) := fun b => by
    by_cases h : b 1 ≤ t
    · rw [Set.indicator_of_mem (show b ∈ {b : Fin 2 → ℝ | b 1 ≤ t} from h),
        Set.indicator_of_mem (show b 1 ∈ Set.Iic t from h)]
      rfl
    · rw [Set.indicator_of_notMem (show b ∉ {b : Fin 2 → ℝ | b 1 ≤ t} from h),
        Set.indicator_of_notMem (show b 1 ∉ Set.Iic t from h)]
  simp_rw [e]
  refine integral_coord_indicator measurableSet_Iic 1 ht (Or.inl ?_)
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1, h2.trans ht.2⟩

private theorem interimPay_vickrey_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ b, (vickrey 2).pay (Function.update b 1 t) 1 ∂draws₂ = t ^ 2 / 2 := by
  simp_rw [vickrey_pay_one]
  have e : ∀ b : Fin 2 → ℝ, {b : Fin 2 → ℝ | b 0 < t}.indicator (· 0) b =
      (Set.Iio t).indicator id (b 0) := fun b => by
    by_cases h : b 0 < t
    · rw [Set.indicator_of_mem (show b ∈ {b : Fin 2 → ℝ | b 0 < t} from h),
        Set.indicator_of_mem (show b 0 ∈ Set.Iio t from h)]
      rfl
    · rw [Set.indicator_of_notMem (show b ∉ {b : Fin 2 → ℝ | b 0 < t} from h),
        Set.indicator_of_notMem (show b 0 ∉ Set.Iio t from h)]
  simp_rw [e]
  refine integral_coord_indicator measurableSet_Iio 0 ht (Or.inr ?_)
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1, h2.le.trans ht.2⟩

/-- **Interim payments.** For a value `t ∈ [0, 1]`, bidder `i` of two pays `t ^ 2 / 2` in
expectation in the truthful second-price auction and in the first-price and all-pay
equilibria. -/
theorem interimPay_two {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    ∫ b, (vickrey 2).pay (Function.update b i t) i ∂draws₂ = t ^ 2 / 2 ∧
    ∫ b, (firstPrice 2).pay
      (Function.update (fun j => firstPriceUniformBid 2 (b j)) i (firstPriceUniformBid 2 t)) i
        ∂draws₂ = t ^ 2 / 2 ∧
    ∫ b, (allPay 2).pay
      (Function.update (fun j => allPayUniformBid 2 (b j)) i (allPayUniformBid 2 t)) i
        ∂draws₂ = t ^ 2 / 2 := by
  have := draws₂_isProbabilityMeasure
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i
    · exact interimPay_vickrey_zero ht
    · exact interimPay_vickrey_one ht
  · have hW := measurableSet_vickreyWinner_update_eq
      (continuous_firstPriceUniformBid 2).measurable coord₂_measurable i
      (firstPriceUniformBid 2 t)
    have hpt : ∀ b : Fin 2 → ℝ, (firstPrice 2).pay
        (Function.update (fun j => firstPriceUniformBid 2 (b j)) i (firstPriceUniformBid 2 t)) i =
        {b : Fin 2 → ℝ | vickreyWinner (Function.update (fun j => firstPriceUniformBid 2 (b j)) i
          (firstPriceUniformBid 2 t)) = i}.indicator (fun _ => firstPriceUniformBid 2 t) b := by
      intro b
      change (Pi.single _ (Function.update (fun j => firstPriceUniformBid 2 (b j)) i
        (firstPriceUniformBid 2 t) _) : Fin 2 → ℝ) i = _
      by_cases h : vickreyWinner (Function.update (fun j => firstPriceUniformBid 2 (b j)) i
          (firstPriceUniformBid 2 t)) = i
      · rw [Set.indicator_of_mem (show b ∈ _ from h), h, Pi.single_eq_same,
          Function.update_self]
      · rw [Set.indicator_of_notMem (show b ∉ _ from h), Pi.single_eq_of_ne (Ne.symm h)]
    simp_rw [hpt]
    rw [integral_indicator_const _ hW, measureReal_vickreyWinner_update_eq_pow coord₂_measurable
      coord₂_indep coord₂_law ((strictMono_firstPriceUniformBid le_rfl).strictMonoOn _) i ht]
    norm_num [firstPriceUniformBid]
    ring
  · change ∫ b, Function.update (fun j => allPayUniformBid 2 (b j)) i (allPayUniformBid 2 t) i
      ∂draws₂ = _
    simp only [Function.update_self, integral_const, probReal_univ, one_smul]
    norm_num [allPayUniformBid]
    ring

/-- Instances: at the value `1 / 2` either bidder wins with probability `1 / 2` and pays `1 / 8`
in expectation in all three formats; at the value `1` it wins surely and pays `1 / 2`. -/
theorem interim_half_and_one (i : Fin 2) :
    ∫ b, (vickrey 2).alloc (Function.update b i (1 / 2)) i ∂draws₂ = 1 / 2 ∧
    ∫ b, (vickrey 2).pay (Function.update b i (1 / 2)) i ∂draws₂ = 1 / 8 ∧
    ∫ b, (firstPrice 2).pay (Function.update (fun j => firstPriceUniformBid 2 (b j)) i
      (firstPriceUniformBid 2 (1 / 2))) i ∂draws₂ = 1 / 8 ∧
    ∫ b, (allPay 2).pay (Function.update (fun j => allPayUniformBid 2 (b j)) i
      (allPayUniformBid 2 (1 / 2))) i ∂draws₂ = 1 / 8 ∧
    ∫ b, (allPay 2).alloc (Function.update (fun j => allPayUniformBid 2 (b j)) i
      (allPayUniformBid 2 1)) i ∂draws₂ = 1 ∧
    ∫ b, (vickrey 2).pay (Function.update b i 1) i ∂draws₂ = 1 / 2 := by
  have hh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨pv, pf, pa⟩ := interimPay_two hh i
  refine ⟨(interimAlloc_two hh i).1, by rw [pv]; norm_num, by rw [pf]; norm_num,
    by rw [pa]; norm_num, (interimAlloc_two h1 i).2.2, by rw [(interimPay_two h1 i).1]; norm_num⟩

/-- **A realized second-price tie.** When both bids are `1 / 2`, bidder `0` wins the tie and
pays the other bid `1 / 2`, while bidder `1` loses the tie and pays `0`: the least-index rule
decides realized ties, which have probability zero. -/
theorem vickrey_realized_tie_two :
    (vickrey 2).pay (Function.update ![0, 1 / 2] 0 (1 / 2)) 0 = 1 / 2 ∧
    (vickrey 2).pay (Function.update ![1 / 2, 0] 1 (1 / 2)) 1 = 0 := by
  rw [vickrey_pay_zero, vickrey_pay_one]
  constructor
  · rw [Set.indicator_of_mem (show (![0, 1 / 2] : Fin 2 → ℝ) ∈
      {b : Fin 2 → ℝ | b 1 ≤ 1 / 2} by simp)]
    simp
  · rw [Set.indicator_of_notMem (show (![1 / 2, 0] : Fin 2 → ℝ) ∉
      {b : Fin 2 → ℝ | b 0 < 1 / 2} by simp)]

/-- **The value `t = 0` and ties.** A zero value is legal and gives interim allocation and
payment `0` in all three formats. The other value ties a given bid with probability zero, so
bidder `0`'s win event `{X₁ ≤ t}` and bidder `1`'s `{X₀ < t}` have the same probability `t`. -/
theorem zeroValue_and_ties (i : Fin 2) (c : ℝ) :
    ∫ b, (vickrey 2).alloc (Function.update b i 0) i ∂draws₂ = 0 ∧
    ∫ b, (vickrey 2).pay (Function.update b i 0) i ∂draws₂ = 0 ∧
    ∫ b, (firstPrice 2).pay
      (Function.update (fun j => firstPriceUniformBid 2 (b j)) i (firstPriceUniformBid 2 0)) i
        ∂draws₂ = 0 ∧
    ∫ b, (allPay 2).pay
      (Function.update (fun j => allPayUniformBid 2 (b j)) i (allPayUniformBid 2 0)) i
        ∂draws₂ = 0 ∧
    draws₂.real {b | b 1 = c} = 0 ∧ draws₂.real {b | b 0 = c} = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hv, hf, ha⟩ := interimPay_two h0 i
  refine ⟨(interimAlloc_two h0 i).1, by rw [hv]; norm_num, by rw [hf]; norm_num,
    by rw [ha]; norm_num, ?_, ?_⟩
  · exact measureReal_comp_eq_uniform (β := id) (coord₂_measurable 1) (coord₂_law 1)
      (Set.injOn_id _) c
  · exact measureReal_comp_eq_uniform (β := id) (coord₂_measurable 0) (coord₂_law 0)
      (Set.injOn_id _) c

/-! ## Exercise 8.2: a losing value bid -/

/-- **A losing value bid.** At the values `(1 / 4, 1)` the second bidder bids its equilibrium
bid `1 / 2` in both formats. If the first bidder bids its value `1 / 4`, it still loses: it pays
`0` with utility `0` in the first-price auction, and pays `1 / 4` with utility `-1 / 4` in the
all-pay auction. Its equilibrium bids `1 / 8` and `1 / 32` also lose, paying `0` and
`1 / 32`. -/
theorem losingValueBid :
    firstPriceUniformBid 2 1 = 1 / 2 ∧ allPayUniformBid 2 1 = 1 / 2 ∧
    vickreyWinner (![1 / 4, 1 / 2] : Fin 2 → ℝ) = 1 ∧
    (firstPrice 2).pay ![1 / 4, 1 / 2] 0 = 0 ∧
    (firstPrice 2).utility 0 (1 / 4) ![1 / 4, 1 / 2] = 0 ∧
    (allPay 2).pay ![1 / 4, 1 / 2] 0 = 1 / 4 ∧
    (allPay 2).utility 0 (1 / 4) ![1 / 4, 1 / 2] = -1 / 4 ∧
    (firstPrice 2).pay ![firstPriceUniformBid 2 (1 / 4), firstPriceUniformBid 2 1] 0 = 0 ∧
    (allPay 2).pay ![allPayUniformBid 2 (1 / 4), allPayUniformBid 2 1] 0 = 1 / 32 := by
  have hwin : ∀ x y : ℝ, x < y → vickreyWinner (![x, y] : Fin 2 → ℝ) = 1 := fun x y hxy =>
    vickreyWinner_eq_of_forall_lt fun j hj => by
      fin_cases j
      · simpa using hxy
      · exact absurd rfl hj
  have hfp : ∀ x y : ℝ, x < y → (firstPrice 2).pay ![x, y] 0 = 0 := fun x y hxy => by
    change (Pi.single (vickreyWinner ![x, y]) _ : Fin 2 → ℝ) 0 = 0
    rw [hwin x y hxy]
    rfl
  refine ⟨by norm_num [firstPriceUniformBid], by norm_num [allPayUniformBid],
    hwin _ _ (by norm_num), hfp _ _ (by norm_num), ?_, rfl, ?_, hfp _ _ ?_, ?_⟩
  · rw [firstPrice_utility_eq, hwin _ _ (by norm_num)]
    rfl
  · rw [allPay_utility_eq, hwin _ _ (by norm_num)]
    norm_num
  · norm_num [firstPriceUniformBid]
  · change allPayUniformBid 2 (1 / 4) = 1 / 32
    norm_num [allPayUniformBid]

end AtlasTeaching.Auctions.FormatExercises
