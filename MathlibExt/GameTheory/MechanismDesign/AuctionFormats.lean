/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism
public import MathlibExt.GameTheory.MechanismDesign.VickreyWinner
public import MathlibExt.Probability.Distributions.BetaOrderStatistic
import MathlibExt.Probability.Distributions.BetaMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Auction formats with uniform values: order statistics and bid shading

A single item is sold to `n` bidders with private values `X 0, …, X (n - 1)`, mutually
independent and uniform on `[0, 1]`. This file compares three sealed-bid formats on the
quasilinear mechanisms of `MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism`, all with
the least-index tie-break `vickreyWinner`:

* the second-price auction `QuasilinearMechanism.vickrey`, where the winner pays
  `vickreyPrice`, the highest other bid;
* the first-price auction `QuasilinearMechanism.firstPrice`, where the winner pays its bid;
* the all-pay auction `QuasilinearMechanism.allPay`, where every bidder pays its bid.

The payments are linked to order statistics in
`MathlibExt.GameTheory.MechanismDesign.VickreyWinner`: `vickreyPrice b` is the second-highest bid
(`vickreyPrice_eq_orderStatistic`) and the winning bid is the highest
(`apply_vickreyWinner_eq_orderStatistic`). With the laws of uniform order statistics from
`MathlibExt.Probability.Distributions.BetaOrderStatistic`, the price has distribution function
`binomTail n (n - 1)` (`measureReal_vickreyPrice_le_uniform`) and mean `(n - 1) / (n + 1)`
(`integral_vickreyPrice_uniform`); for three bidders the mean is `1 / 2`
(`integral_vickreyPrice_three_uniform`).

Against opponents who bid `β (X j)` with `β` strictly increasing on `[0, 1]`, a bid `β y` with
`y ∈ [0, 1]` wins with probability `y ^ (n - 1)` under the least-index tie-break
(`measureReal_vickreyWinner_update_eq_pow`). Ties are null, since an opponent's bid equals a
given bid with probability zero (`measureReal_comp_eq_uniform`), so the tie-break does not affect
this probability. For `n ≥ 2`, the bids
`β_FP(t) = (n - 1) t / n` (`QuasilinearMechanism.firstPriceUniformBid`) and
`β_AP(t) = (n - 1) t ^ n / n` (`QuasilinearMechanism.allPayUniformBid`) are symmetric
Bayes–Nash equilibria: no bid `z ≥ 0`, including bids above `(n - 1) / n`, does better for any
value in `[0, 1]` (`QuasilinearMechanism.firstPrice_bayesNash_uniform`,
`QuasilinearMechanism.allPay_bayesNash_uniform`). Both give a bidder of value `v` the interim
utility `v ^ n / n`, and the expected sums of the actual payments of all three formats are
`(n - 1) / (n + 1)` (`QuasilinearMechanism.integral_vickrey_revenue_uniform`,
`QuasilinearMechanism.integral_firstPrice_revenue_uniform`,
`QuasilinearMechanism.integral_allPay_revenue_uniform`), although the realized receipts differ
from profile to profile.

## References

Primary sources:

* W. Vickrey, *Counterspeculation, auctions, and competitive sealed tenders*, J. Finance 16
  (1961), 8–37, p. 15 (ties broken by a random drawing), pp. 16–17 ("the homogeneous rectangular
  case") and Appendix I, pp. 29–31. In his sealed high-bid game, which he calls the Dutch
  auction, each of `N` bidders with values uniform on `(0, 1)` bids `(N - 1) / N` times its
  value, and Vickrey states without proof that no bidder gains by deviating. Appendix I computes
  the expected price `(N - 1) / (N + 1)`, both for this game and for the progressive auction,
  whose price is the second-highest value.
* J. G. Riley and W. F. Samuelson, *Optimal auctions*, Amer. Econ. Rev. 71 (1981), 381–392,
  Proposition 1, p. 383, proved on pp. 383–384. With independent, identically distributed values
  and risk-neutral buyers, consider any auction rule in which the highest bid wins, the bidders
  are treated alike and a common strictly increasing equilibrium exists. Its expected revenue
  depends only on the lowest value `v_*` at which bidding is worthwhile, so rules with the same
  `v_*` yield the same expected revenue. A bidder of value `v` then expects to pay
  `v F(v) ^ (n - 1) - ∫ F ^ (n - 1)`, integrated from the lowest participating value
  (equation (8b), p. 384). An all-pay bidder pays its bid, so (8b) with `F(v) = v` gives
  `β_AP`. The proof compares the equilibrium bid only with bids in the range of the equilibrium
  strategy, through a first-order condition. The paper's Example 1, the "sad loser auction"
  (p. 387), is a different rule: two buyers pay an entry fee, and only the lower bidder pays its
  bid.
* V. Krishna and J. Morgan, *An analysis of the war of attrition and the all-pay auction*,
  J. Econom. Theory 72 (1997), 343–362, Section 4, Theorem 2 and (11), p. 351: the symmetric
  equilibrium `β(x) = ∫ v(t, t) f_{Y₁}(t | t) dt` of the all-pay auction with affiliated signals,
  ties split equally. Its proof rules out bids above the equilibrium range and compares every bid
  in it, so it covers every deviation. With independent values uniform on `[0, 1]`,
  `v(t, t) = t` and `f_{Y₁}(t | t) = (n - 1) t ^ (n - 2)`, so `β = β_AP`.

Textbook treatments:

* N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, Section 9.6.2, pp. 234–236, Lemma 9.45, p. 235 (two uniform
  bidders bid half their values), and Section 9.6.3, p. 236 (both formats collect `1 / 3`;
  revenue equivalence).
* V. Krishna, *Auction Theory*, 2nd ed., Academic Press, 2010, Chapter 2 (the first-price
  auction) and Section 3.2.1 (unusual auctions, including the all-pay auction).

This file adds the following to those sources. For the first-price auction, it proves for every
`n ≥ 2` that no legal bid `z ≥ 0`, including bids above `(n - 1) / n`, beats the equilibrium bid:
Nisan et al. prove the two-bidder case, and Vickrey states the general case without proof. For
the all-pay auction the same comparison follows Krishna and Morgan's proof. In both formats,
the mechanisms break ties by the least index, ties are shown to have probability zero
(`measureReal_comp_eq_uniform`), and the expectations are integrals on an arbitrary probability
space carrying independent uniform values.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.Statistics.Measurement

namespace MathlibExt.GameTheory.MechanismDesign

section VickreyRevenue

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Fin n → Ω → ℝ}

/-- **Expected Vickrey price with uniform values.** For `n ≥ 2` mutually independent bidder
values, each uniform on `[0, 1]`, the expected price `vickreyPrice` of the second-price auction
under truthful bids is `(n - 1) / (n + 1)`: the price is the second-highest value, whose law is
`Beta(n - 1, 2)`. -/
theorem integral_vickreyPrice_uniform [Nonempty (Fin n)] (hn : 2 ≤ n)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    ∫ ω, vickreyPrice (fun j => X j ω) ∂μ = ((n : ℝ) - 1) / (n + 1) := by
  have hY := hasLaw_orderStatistic_betaMeasure hX hind hlaw ⟨n - 2, by omega⟩
  simp_rw [vickreyPrice_eq_orderStatistic hn]
  have e : (((⟨n - 2, by omega⟩ : Fin n) : ℕ) : ℝ) = (n : ℝ) - 2 := by
    change ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hY.integral_eq, integral_id_betaMeasure (by positivity) (by rw [e]; linarith), e]
  congr 1 <;> ring

/-- **Three bidders: the expected Vickrey price is `1 / 2`.** For three mutually independent
bidder values, each uniform on `[0, 1]`, the expected price of the second-price auction is the
mean `1 / 2` of the middle order statistic, whose law is `Beta(2, 2)`. -/
theorem integral_vickreyPrice_three_uniform {X : Fin 3 → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun X μ) (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    ∫ ω, vickreyPrice (fun j => X j ω) ∂μ = 1 / 2 := by
  rw [integral_vickreyPrice_uniform (by norm_num) hX hind hlaw]
  norm_num

end VickreyRevenue

section WinningEvents

variable {n : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Fin n → Ω → ℝ}

/-- The event that bidder `i`, bidding `z` against the bids `β (X j)` of the others, wins is
measurable. -/
theorem measurableSet_vickreyWinner_update_eq [Nonempty (Fin n)] {β : ℝ → ℝ}
    (hβ : Measurable β) (hX : ∀ j, Measurable (X j)) (i : Fin n) (z : ℝ) :
    MeasurableSet {ω | vickreyWinner (Function.update (fun j => β (X j ω)) i z) = i} := by
  have hb : ∀ j, Measurable fun ω => Function.update (fun j => β (X j ω)) i z j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact measurable_const
    · simp only [Function.update_of_ne hj]
      exact hβ.comp (hX j)
  exact (measurableSet_vickreyWinner_eq i).preimage (Measurable.of_eval hb)

/-- The uniform law on `[0, 1]` gives `(-∞, y]` the mass `y` for `y ∈ [0, 1]`. -/
private theorem uniform_real_Iic {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iic y) = y := by
  have hset : Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 y := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.trans hy.2⟩
  rw [measureReal_restrict_apply measurableSet_Iic, hset, Real.volume_real_Icc, sub_zero,
    max_eq_left hy.1]

/-- The uniform law on `[0, 1]` gives `(-∞, y)` the mass `y` for `y ∈ [0, 1]`. -/
private theorem uniform_real_Iio {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iio y) = y := by
  have hset : Set.Iio y ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 y := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.le.trans hy.2⟩
  rw [measureReal_restrict_apply measurableSet_Iio, hset, Real.volume_real_Ico, sub_zero,
    max_eq_left hy.1]

/-- For independent `X j` with a common probability `p` of `X j ∈ S`, all bidders other than
`i` land in `S` with probability `p ^ (n - 1)`. -/
private theorem measureReal_forall_ne_mem (hind : iIndepFun X μ) (i : Fin n) {S : Set ℝ}
    (hS : MeasurableSet S) {p : ℝ} (hp : ∀ j, μ.real (X j ⁻¹' S) = p) :
    μ.real {ω | ∀ j, j ≠ i → X j ω ∈ S} = p ^ (n - 1) := by
  have hset : {ω | ∀ j, j ≠ i → X j ω ∈ S} = ⋂ j ∈ univ.erase i, X j ⁻¹' S := by
    ext ω
    simp
  rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ (sets := fun _ => S)
    (fun _ _ => hS), ENNReal.toReal_prod]
  simp_rw [← measureReal_def, hp]
  rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- **Interim win probability against a symmetric increasing strategy.** Let the bidder values
`X j` be mutually independent and uniform on `[0, 1]`, and let every bidder `j ≠ i` bid
`β (X j)` for a `β` strictly increasing on `[0, 1]`. If bidder `i` bids `β y` for some
`y ∈ [0, 1]`, it wins (under the least-index tie-break) with probability `y ^ (n - 1)`: ties
have probability zero. -/
theorem measureReal_vickreyWinner_update_eq_pow [Nonempty (Fin n)]
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (Set.Icc 0 1)) (i : Fin n) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    μ.real {ω | vickreyWinner (Function.update (fun j => β (X j ω)) i (β y)) = i} =
      y ^ (n - 1) := by
  have := hind.isProbabilityMeasure
  have hae : ∀ᵐ ω ∂μ, ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro j
    have h1 : ∀ᵐ x ∂(μ.map (X j)), x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hlaw j]
      exact ae_restrict_mem measurableSet_Icc
    exact ae_of_ae_map (hX j).aemeasurable h1
  have hA : μ.real {ω | ∀ j, j ≠ i → X j ω ∈ Set.Iio y} = y ^ (n - 1) :=
    measureReal_forall_ne_mem hind i measurableSet_Iio fun j => by
      rw [← map_measureReal_apply (hX j) measurableSet_Iio, hlaw j, uniform_real_Iio hy]
  have hB : μ.real {ω | ∀ j, j ≠ i → X j ω ∈ Set.Iic y} = y ^ (n - 1) :=
    measureReal_forall_ne_mem hind i measurableSet_Iic fun j => by
      rw [← map_measureReal_apply (hX j) measurableSet_Iic, hlaw j, uniform_real_Iic hy]
  have hAW : {ω | ∀ j, j ≠ i → X j ω ∈ Set.Iio y} ≤ᵐ[μ]
      {ω | vickreyWinner (Function.update (fun j => β (X j ω)) i (β y)) = i} := by
    filter_upwards [hae] with ω hω hAω
    have hA' : ∀ j, j ≠ i → X j ω < y := hAω
    change vickreyWinner (Function.update (fun j => β (X j ω)) i (β y)) = i
    apply vickreyWinner_eq_of_forall_lt
    intro j hj
    rw [Function.update_self, Function.update_of_ne hj]
    exact hβ (hω j) hy (hA' j hj)
  have hWB : {ω | vickreyWinner (Function.update (fun j => β (X j ω)) i (β y)) = i} ≤ᵐ[μ]
      {ω | ∀ j, j ≠ i → X j ω ∈ Set.Iic y} := by
    filter_upwards [hae] with ω hω hWω
    have hW' : vickreyWinner (Function.update (fun j => β (X j ω)) i (β y)) = i := hWω
    change ∀ j, j ≠ i → X j ω ≤ y
    intro j hj
    have h := vickreyWinner_max (Function.update (fun j => β (X j ω)) i (β y)) j
    rw [hW', Function.update_self, Function.update_of_ne hj] at h
    exact (hβ.le_iff_le (hω j) hy).1 h
  apply le_antisymm
  · rw [← hB, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hWB)
  · rw [← hA, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hAW)

/-- **Distribution function of the Vickrey price.** For `n ≥ 2` mutually independent bidder
values, each uniform on `[0, 1]`, and `t ∈ [0, 1]`, the truthful Vickrey price is at most `t`
with probability `binomTail n (n - 1) t`: at least `n - 1` values are at most `t`. -/
theorem measureReal_vickreyPrice_le_uniform [Nonempty (Fin n)] (hn : 2 ≤ n)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    μ.real {ω | vickreyPrice (fun j => X j ω) ≤ t} = binomTail n (n - 1) t := by
  have hp : ∀ j, μ.real {ω | X j ω ≤ t} = t := fun j => by
    change μ.real (X j ⁻¹' Set.Iic t) = t
    rw [← map_measureReal_apply (hX j) measurableSet_Iic, hlaw j, uniform_real_Iic ht]
  simp_rw [vickreyPrice_eq_orderStatistic hn]
  rw [measureReal_orderStatistic_le hX hind hp ⟨n - 2, by omega⟩]
  congr 1
  change n - 2 + 1 = n - 1
  omega

/-- **Distributional ties are null.** If `Y` is uniform on `[0, 1]` and the bid function `β` is
injective on `[0, 1]`, the bid `β (Y ω)` equals any given real `c` with probability zero. -/
theorem measureReal_comp_eq_uniform {Y : Ω → ℝ} (hY : Measurable Y)
    (hlaw : μ.map Y = volume.restrict (Set.Icc 0 1)) {β : ℝ → ℝ}
    (hinj : Set.InjOn β (Set.Icc 0 1)) (c : ℝ) : μ.real {ω | β (Y ω) = c} = 0 := by
  have hfin : ({x : ℝ | β x = c} ∩ Set.Icc 0 1).Finite := by
    refine Set.Subsingleton.finite ?_
    rintro x ⟨hx, hx01⟩ y ⟨hy, hy01⟩
    exact hinj hx01 hy01 (hx.trans hy.symm)
  have hT : MeasurableSet (({x : ℝ | β x = c} ∩ Set.Icc 0 1) ∪ (Set.Icc 0 1)ᶜ) :=
    hfin.measurableSet.union measurableSet_Icc.compl
  have hnull : μ (Y ⁻¹' (({x : ℝ | β x = c} ∩ Set.Icc 0 1) ∪ (Set.Icc 0 1)ᶜ)) = 0 := by
    rw [← Measure.map_apply hY hT, hlaw, Measure.restrict_apply hT,
      Set.union_inter_distrib_right, Set.compl_inter_self, Set.union_empty]
    exact measure_mono_null Set.inter_subset_left (hfin.measure_zero _)
  have hsub : {ω | β (Y ω) = c} ⊆
      Y ⁻¹' (({x : ℝ | β x = c} ∩ Set.Icc 0 1) ∪ (Set.Icc 0 1)ᶜ) := by
    intro ω hω
    by_cases h : Y ω ∈ Set.Icc 0 1
    · exact Or.inl ⟨hω, h⟩
    · exact Or.inr h
  rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]

end WinningEvents

/-- A Bernoulli-type inequality: for `v, y ≥ 0` and `n ≥ 1`,
`n v y ^ (n - 1) - (n - 1) y ^ n ≤ v ^ n`. -/
private theorem mul_pow_sub_le_pow (n : ℕ) (hn : 1 ≤ n) {v y : ℝ} (hv : 0 ≤ v)
    (hy : 0 ≤ y) : (n : ℝ) * v * y ^ (n - 1) - ((n : ℝ) - 1) * y ^ n ≤ v ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases hy.eq_or_lt with rfl | hy'
  · rcases m with _ | m
    · simp
    · simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        zero_pow, mul_zero, sub_zero]
      positivity
  · set t := v / y with ht
    have htn : 0 ≤ t := div_nonneg hv hy
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ t - 1 by linarith) (m + 1)
    rw [add_sub_cancel] at hb
    have hv' : v = t * y := by rw [ht]; field_simp
    rw [hv']
    have e : ((m + 1 : ℕ) : ℝ) * (t * y) * y ^ m - (((m + 1 : ℕ) : ℝ) - 1) * y ^ (m + 1) =
        (1 + ((m + 1 : ℕ) : ℝ) * (t - 1)) * y ^ (m + 1) := by
      push_cast
      ring
    rw [e, mul_pow]
    exact mul_le_mul_of_nonneg_right hb (by positivity)

namespace QuasilinearMechanism

variable {n : ℕ}

/-- **The all-pay auction as a quasilinear mechanism.** With a positive number of bidders
`Fin n`, the item goes to `vickreyWinner b`, the least index among the highest bids, and every
bidder pays its own bid, win or lose. Every allocation is a unit vector. -/
noncomputable def allPay (n : ℕ) [Nonempty (Fin n)] :
    QuasilinearMechanism (Fin n) (unitVectors (Fin n)) where
  alloc b := Pi.single (vickreyWinner b) 1
  pay b := b
  alloc_mem b _ := ⟨vickreyWinner b, rfl⟩

/-- First-price utilities: the winner gets `v - b i`, every loser gets `0`. -/
theorem firstPrice_utility_eq [Nonempty (Fin n)] (i : Fin n) (v : ℝ) (b : Fin n → ℝ) :
    (firstPrice n).utility i v b = if vickreyWinner b = i then v - b i else 0 := by
  change v * (Pi.single (vickreyWinner b) (1 : ℝ) : Fin n → ℝ) i
      - (Pi.single (vickreyWinner b) (b (vickreyWinner b)) : Fin n → ℝ) i = _
  by_cases h : vickreyWinner b = i
  · rw [ite_eq_left h, h, Pi.single_eq_same, Pi.single_eq_same, mul_one]
  · rw [ite_eq_right h, Pi.single_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne (Ne.symm h), mul_zero,
      sub_zero]

/-- All-pay utilities: the winner gets `v - b i`, every loser gets `- b i`. -/
theorem allPay_utility_eq [Nonempty (Fin n)] (i : Fin n) (v : ℝ) (b : Fin n → ℝ) :
    (allPay n).utility i v b = (if vickreyWinner b = i then v else 0) - b i := by
  change v * (Pi.single (vickreyWinner b) (1 : ℝ) : Fin n → ℝ) i - b i = _
  by_cases h : vickreyWinner b = i
  · rw [ite_eq_left h, h, Pi.single_eq_same, mul_one]
  · rw [ite_eq_right h, Pi.single_eq_of_ne (Ne.symm h), mul_zero]

/-- **First-price bid for uniform values.** `firstPriceUniformBid n t = (n - 1) / n * t`, that
is `β_FP(t) = (n - 1) t / n`. For `n ≥ 2` bidders with independent values uniform on `[0, 1]` it
is a symmetric equilibrium of `firstPrice n` (`firstPrice_bayesNash_uniform`). -/
noncomputable def firstPriceUniformBid (n : ℕ) (t : ℝ) : ℝ := ((n : ℝ) - 1) / n * t

/-- **All-pay bid for uniform values.** `allPayUniformBid n t = (n - 1) / n * t ^ n`, that is
`β_AP(t) = (n - 1) t ^ n / n`. For `n ≥ 2` bidders with independent values uniform on `[0, 1]` it
is a symmetric equilibrium of `allPay n` (`allPay_bayesNash_uniform`). -/
noncomputable def allPayUniformBid (n : ℕ) (t : ℝ) : ℝ := ((n : ℝ) - 1) / n * t ^ n

private theorem coeff_pos (hn : 2 ≤ n) : 0 < ((n : ℝ) - 1) / n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (by linarith) (by linarith)

theorem continuous_firstPriceUniformBid (n : ℕ) : Continuous (firstPriceUniformBid n) := by
  unfold firstPriceUniformBid
  fun_prop

theorem continuous_allPayUniformBid (n : ℕ) : Continuous (allPayUniformBid n) := by
  unfold allPayUniformBid
  fun_prop

theorem strictMono_firstPriceUniformBid (hn : 2 ≤ n) : StrictMono (firstPriceUniformBid n) :=
  fun _ _ hab => mul_lt_mul_of_pos_left hab (coeff_pos hn)

theorem strictMonoOn_allPayUniformBid (hn : 2 ≤ n) :
    StrictMonoOn (allPayUniformBid n) (Set.Icc 0 1) :=
  fun _ ha _ _ hab => mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha.1 (by omega)) (coeff_pos hn)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Fin n → Ω → ℝ}

/-- **Expected first-price utility of an arbitrary bid.** Against the bids `β (X j)` of the
others, bidder `i` with value `v` bidding `z` gets the integrated utility `μ(i wins) * (v - z)`:
for a probability measure `μ`, the probability that `i` wins times `v - z`. -/
theorem integral_firstPrice_utility_update [Nonempty (Fin n)] {β : ℝ → ℝ} (hβ : Measurable β)
    (hX : ∀ j, Measurable (X j)) (i : Fin n) (v z : ℝ) :
    ∫ ω, (firstPrice n).utility i v (Function.update (fun j => β (X j ω)) i z) ∂μ =
      μ.real {ω | vickreyWinner (Function.update (fun j => β (X j ω)) i z) = i} * (v - z) := by
  have hW := measurableSet_vickreyWinner_update_eq hβ hX i z
  rw [← smul_eq_mul, ← integral_indicator_const _ hW]
  congr 1
  funext ω
  rw [firstPrice_utility_eq, Function.update_self]
  by_cases h : vickreyWinner (Function.update (fun j => β (X j ω)) i z) = i
  · rw [ite_eq_left h, Set.indicator_of_mem (show ω ∈ _ from h)]
  · rw [ite_eq_right h, Set.indicator_of_notMem (show ω ∉ _ from h)]

/-- **Expected all-pay utility of an arbitrary bid.** Against the bids `β (X j)` of the
others, bidder `i` with value `v` bidding `z` gets expected utility `P(i wins) * v - z`, where
`P(i wins)` is the probability that `i` wins: it pays `z` whether or not it wins. -/
theorem integral_allPay_utility_update [Nonempty (Fin n)] [IsProbabilityMeasure μ]
    {β : ℝ → ℝ} (hβ : Measurable β) (hX : ∀ j, Measurable (X j)) (i : Fin n) (v z : ℝ) :
    ∫ ω, (allPay n).utility i v (Function.update (fun j => β (X j ω)) i z) ∂μ =
      μ.real {ω | vickreyWinner (Function.update (fun j => β (X j ω)) i z) = i} * v - z := by
  have hW := measurableSet_vickreyWinner_update_eq hβ hX i z
  have h : ∀ ω, (allPay n).utility i v (Function.update (fun j => β (X j ω)) i z) =
      {ω | vickreyWinner (Function.update (fun j => β (X j ω)) i z) = i}.indicator
        (fun _ => v) ω - z := by
    intro ω
    rw [allPay_utility_eq, Function.update_self]
    by_cases h : vickreyWinner (Function.update (fun j => β (X j ω)) i z) = i
    · rw [ite_eq_left h, Set.indicator_of_mem (show ω ∈ _ from h)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (show ω ∉ _ from h)]
  simp_rw [h]
  rw [integral_sub ((integrable_const v).indicator hW) (integrable_const z),
    integral_indicator_const _ hW, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
    one_mul]

/-- Expected first-price utility of bidding `β_FP(y)`, `y ∈ [0, 1]`, against `β_FP`:
`y ^ (n - 1) * (v - β_FP(y))`. -/
theorem integral_firstPrice_utility_uniformBid [Nonempty (Fin n)] (hn : 2 ≤ n)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) (i : Fin n) (v : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc 0 1) :
    ∫ ω, (firstPrice n).utility i v
        (Function.update (fun j => firstPriceUniformBid n (X j ω)) i (firstPriceUniformBid n y))
        ∂μ = y ^ (n - 1) * (v - firstPriceUniformBid n y) := by
  rw [integral_firstPrice_utility_update (continuous_firstPriceUniformBid n).measurable hX,
    measureReal_vickreyWinner_update_eq_pow hX hind hlaw
      ((strictMono_firstPriceUniformBid hn).strictMonoOn _) i hy]

/-- Expected all-pay utility of bidding `β_AP(y)`, `y ∈ [0, 1]`, against `β_AP`:
`y ^ (n - 1) * v - β_AP(y)`. -/
theorem integral_allPay_utility_uniformBid [Nonempty (Fin n)] (hn : 2 ≤ n)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) (i : Fin n) (v : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc 0 1) :
    ∫ ω, (allPay n).utility i v
        (Function.update (fun j => allPayUniformBid n (X j ω)) i (allPayUniformBid n y)) ∂μ =
      y ^ (n - 1) * v - allPayUniformBid n y := by
  have := hind.isProbabilityMeasure
  rw [integral_allPay_utility_update (continuous_allPayUniformBid n).measurable hX,
    measureReal_vickreyWinner_update_eq_pow hX hind hlaw (strictMonoOn_allPayUniformBid hn) i hy]

/-- At the equilibrium bid, a first-price bidder with value `v ∈ [0, 1]` expects `v ^ n / n`. -/
theorem integral_firstPrice_utility_equilibrium [Nonempty (Fin n)] (hn : 2 ≤ n)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) (i : Fin n) {v : ℝ}
    (hv : v ∈ Set.Icc 0 1) :
    ∫ ω, (firstPrice n).utility i v
        (Function.update (fun j => firstPriceUniformBid n (X j ω)) i (firstPriceUniformBid n v))
        ∂μ = v ^ n / n := by
  rw [integral_firstPrice_utility_uniformBid hn hX hind hlaw i v hv]
  have hvn : v ^ n = v ^ (n - 1) * v := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ) ≠ 0 := by linarith
  rw [hvn]
  unfold firstPriceUniformBid
  field_simp
  ring

/-- At the equilibrium bid, an all-pay bidder with value `v ∈ [0, 1]` expects `v ^ n / n`. -/
theorem integral_allPay_utility_equilibrium [Nonempty (Fin n)] (hn : 2 ≤ n)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) (i : Fin n) {v : ℝ}
    (hv : v ∈ Set.Icc 0 1) :
    ∫ ω, (allPay n).utility i v
        (Function.update (fun j => allPayUniformBid n (X j ω)) i (allPayUniformBid n v)) ∂μ =
      v ^ n / n := by
  rw [integral_allPay_utility_uniformBid hn hX hind hlaw i v hv]
  have hvn : v ^ n = v ^ (n - 1) * v := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ) ≠ 0 := by linarith
  unfold allPayUniformBid
  rw [hvn]
  field_simp
  ring

/-- **First-price Bayes–Nash equilibrium with uniform values.** Let `n ≥ 2` bidder values be
mutually independent and uniform on `[0, 1]`, and let every bidder `j ≠ i` bid
`β_FP(X j) = (n - 1) X j / n` in the first-price auction `firstPrice n`. For a value
`v ∈ [0, 1]`, no legal bid `z ≥ 0`, including bids above the equilibrium range
`[0, (n - 1) / n]`, gives bidder `i` a higher expected utility than `β_FP(v)`.

Sources: W. Vickrey (1961), p. 16, gives this bid for `N` bidders and states without proof that
no deviation is profitable; Nisan et al. (2007), Lemma 9.45, prove the case of two bidders. The
comparison with every bid `z ≥ 0` for `n ≥ 3`, with ties shown to have probability zero, is
proved here. -/
theorem firstPrice_bayesNash_uniform [Nonempty (Fin n)] (hn : 2 ≤ n)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) (i : Fin n) {v : ℝ}
    (hv : v ∈ Set.Icc 0 1) {z : ℝ} (hz : 0 ≤ z) :
    ∫ ω, (firstPrice n).utility i v
        (Function.update (fun j => firstPriceUniformBid n (X j ω)) i z) ∂μ ≤
      ∫ ω, (firstPrice n).utility i v
        (Function.update (fun j => firstPriceUniformBid n (X j ω)) i (firstPriceUniformBid n v))
        ∂μ := by
  have := hind.isProbabilityMeasure
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [integral_firstPrice_utility_equilibrium hn hX hind hlaw i hv]
  by_cases hzc : z ≤ ((n : ℝ) - 1) / n
  · have hy : (n : ℝ) * z / (n - 1) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by positivity) (by linarith), ?_⟩
      rw [div_le_one (by linarith)]
      rw [le_div_iff₀ (by linarith)] at hzc
      linarith
    have hzy : z = firstPriceUniformBid n ((n : ℝ) * z / (n - 1)) := by
      unfold firstPriceUniformBid
      field_simp
    rw [hzy, integral_firstPrice_utility_uniformBid hn hX hind hlaw i v hy]
    generalize (n : ℝ) * z / (n - 1) = y at hy ⊢
    have key := mul_pow_sub_le_pow n (by omega) hv.1 hy.1
    have hyn : y ^ n = y ^ (n - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have e : y ^ (n - 1) * (v - firstPriceUniformBid n y) =
        ((n : ℝ) * v * y ^ (n - 1) - ((n : ℝ) - 1) * y ^ n) / n := by
      unfold firstPriceUniformBid
      rw [hyn]
      field_simp
    rw [e]
    gcongr
  · rw [not_le] at hzc
    rw [integral_firstPrice_utility_update (continuous_firstPriceUniformBid n).measurable hX]
    have hP0 : 0 ≤ μ.real {ω | vickreyWinner
        (Function.update (fun j => firstPriceUniformBid n (X j ω)) i z) = i} := measureReal_nonneg
    have hP1 : μ.real {ω | vickreyWinner
        (Function.update (fun j => firstPriceUniformBid n (X j ω)) i z) = i} ≤ 1 :=
      measureReal_le_one
    have key := mul_pow_sub_le_pow n (by omega) hv.1 zero_le_one
    simp only [one_pow, mul_one] at key
    have h2 : v - ((n : ℝ) - 1) / n ≤ v ^ n / n := by
      have e : v - ((n : ℝ) - 1) / n = ((n : ℝ) * v - ((n : ℝ) - 1)) / n := by
        field_simp
      rw [e]
      gcongr
    have hvn : 0 ≤ v ^ n / n := by have := hv.1; positivity
    rcases le_or_gt v z with hvz | hvz <;> nlinarith

/-- **All-pay Bayes–Nash equilibrium with uniform values.** Let `n ≥ 2` bidder values be
mutually independent and uniform on `[0, 1]`, and let every bidder `j ≠ i` bid
`β_AP(X j) = (n - 1) X j ^ n / n` in the all-pay auction `allPay n`, where every bidder pays its
bid. For a value `v ∈ [0, 1]`, no legal bid `z ≥ 0`, including bids above the equilibrium range
`[0, (n - 1) / n]`, gives bidder `i` a higher expected utility than `β_AP(v)`.

Sources: V. Krishna and J. Morgan (1997), Section 4, Theorem 2 and (11), p. 351, whose
equilibrium specializes to `β_AP` for independent uniform values and whose proof also compares
every bid; J. G. Riley and W. F. Samuelson (1981), equation (8b), p. 384, whose expected payment
gives the same bid for a strictly increasing equilibrium. This theorem states the comparison for
the least-index tie-break, under which ties have probability zero, on an arbitrary probability
space. -/
theorem allPay_bayesNash_uniform [Nonempty (Fin n)] (hn : 2 ≤ n)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) (i : Fin n) {v : ℝ}
    (hv : v ∈ Set.Icc 0 1) {z : ℝ} (hz : 0 ≤ z) :
    ∫ ω, (allPay n).utility i v
        (Function.update (fun j => allPayUniformBid n (X j ω)) i z) ∂μ ≤
      ∫ ω, (allPay n).utility i v
        (Function.update (fun j => allPayUniformBid n (X j ω)) i (allPayUniformBid n v)) ∂μ := by
  have := hind.isProbabilityMeasure
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  rw [integral_allPay_utility_equilibrium hn hX hind hlaw i hv]
  by_cases hzc : z ≤ ((n : ℝ) - 1) / n
  · have h0 : allPayUniformBid n 0 = 0 := by
      simp [allPayUniformBid, zero_pow (show n ≠ 0 by omega)]
    have h1 : allPayUniformBid n 1 = ((n : ℝ) - 1) / n := by simp [allPayUniformBid]
    obtain ⟨y, hy, hyz⟩ : z ∈ allPayUniformBid n '' Set.Icc 0 1 := by
      apply intermediate_value_Icc zero_le_one (continuous_allPayUniformBid n).continuousOn
      rw [h0, h1]
      exact ⟨hz, hzc⟩
    rw [← hyz, integral_allPay_utility_uniformBid hn hX hind hlaw i v hy]
    have key := mul_pow_sub_le_pow n (by omega) hv.1 hy.1
    have e : y ^ (n - 1) * v - allPayUniformBid n y =
        ((n : ℝ) * v * y ^ (n - 1) - ((n : ℝ) - 1) * y ^ n) / n := by
      unfold allPayUniformBid
      field_simp
    rw [e]
    gcongr
  · rw [not_le] at hzc
    rw [integral_allPay_utility_update (continuous_allPayUniformBid n).measurable hX]
    have hP1 : μ.real {ω | vickreyWinner
        (Function.update (fun j => allPayUniformBid n (X j ω)) i z) = i} ≤ 1 :=
      measureReal_le_one
    have key := mul_pow_sub_le_pow n (by omega) hv.1 zero_le_one
    simp only [one_pow, mul_one] at key
    have h2 : v - ((n : ℝ) - 1) / n ≤ v ^ n / n := by
      have e : v - ((n : ℝ) - 1) / n = ((n : ℝ) * v - ((n : ℝ) - 1)) / n := by
        field_simp
      rw [e]
      gcongr
    have := hv.1
    nlinarith

/-- The payments of the first-price auction sum to the winning bid. -/
theorem sum_firstPrice_pay [Nonempty (Fin n)] (b : Fin n → ℝ) :
    ∑ i, (firstPrice n).pay b i = b (vickreyWinner b) := by
  change ∑ i, (Pi.single (vickreyWinner b) (b (vickreyWinner b)) : Fin n → ℝ) i = _
  rw [Finset.sum_pi_single', ite_eq_left (mem_univ _)]

/-- The payments of the Vickrey auction sum to the Vickrey price. -/
theorem sum_vickrey_pay [Nonempty (Fin n)] (b : Fin n → ℝ) :
    ∑ i, (vickrey n).pay b i = vickreyPrice b := by
  change ∑ i, (Pi.single (vickreyWinner b) (vickreyPrice b) : Fin n → ℝ) i = _
  rw [Finset.sum_pi_single', ite_eq_left (mem_univ _)]

/-- The payments of the all-pay auction sum to the sum of all bids. -/
theorem sum_allPay_pay [Nonempty (Fin n)] (b : Fin n → ℝ) :
    ∑ i, (allPay n).pay b i = ∑ i, b i :=
  rfl

/-- **Vickrey receipts with uniform values.** Under truthful bidding, the expected sum of the
payments of `vickrey n` with `n ≥ 2` independent uniform values is `(n - 1) / (n + 1)`. -/
theorem integral_vickrey_revenue_uniform [Nonempty (Fin n)] (hn : 2 ≤ n)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    ∫ ω, ∑ i, (vickrey n).pay (fun j => X j ω) i ∂μ = ((n : ℝ) - 1) / (n + 1) := by
  simp_rw [sum_vickrey_pay]
  exact integral_vickreyPrice_uniform hn hX hind hlaw

/-- **First-price receipts with uniform values.** At the equilibrium `β_FP`, the expected sum
of the payments of `firstPrice n` with `n ≥ 2` independent uniform values is
`(n - 1) / (n + 1)`: the winner pays `β_FP` of the highest value, whose law is `Beta(n, 1)`. -/
theorem integral_firstPrice_revenue_uniform [Nonempty (Fin n)] (hn : 2 ≤ n)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    ∫ ω, ∑ i, (firstPrice n).pay (fun j => firstPriceUniformBid n (X j ω)) i ∂μ =
      ((n : ℝ) - 1) / (n + 1) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcomp : ∀ (ω : Ω) (k : Fin n),
      orderStatistic (fun j => firstPriceUniformBid n (X j ω)) k =
        firstPriceUniformBid n (orderStatistic (fun j => X j ω) k) := fun ω k =>
    orderStatistic_comp_of_monotone (x := fun j => X j ω)
      (strictMono_firstPriceUniformBid hn).monotone k
  have hpt : ∀ ω, ∑ i, (firstPrice n).pay (fun j => firstPriceUniformBid n (X j ω)) i =
      firstPriceUniformBid n (orderStatistic (fun j => X j ω)
        ⟨n - 1, Nat.sub_lt (Fin.pos_iff_nonempty.2 ‹_›) one_pos⟩) := by
    intro ω
    rw [sum_firstPrice_pay, ← hcomp]
    exact apply_vickreyWinner_eq_orderStatistic (fun j => firstPriceUniformBid n (X j ω))
  simp_rw [hpt]
  have hY := hasLaw_orderStatistic_betaMeasure hX hind hlaw
    ⟨n - 1, Nat.sub_lt (Fin.pos_iff_nonempty.2 ‹_›) one_pos⟩
  have h := hY.integral_comp (f := firstPriceUniformBid n)
    (continuous_firstPriceUniformBid n).aestronglyMeasurable
  simp only [Function.comp_apply] at h
  rw [h]
  have e : (((⟨n - 1, Nat.sub_lt (Fin.pos_iff_nonempty.2 ‹_›) one_pos⟩ : Fin n) : ℕ) : ℝ) =
      (n : ℝ) - 1 := by
    change ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  unfold firstPriceUniformBid
  rw [integral_const_mul, integral_id_betaMeasure (by positivity) (by rw [e]; linarith), e,
    show (n : ℝ) - 1 + 1 = n by ring, show (n : ℝ) - (n - 1) = 1 by ring]
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by linarith
  field_simp

/-- **All-pay receipts with uniform values.** At the equilibrium `β_AP`, the expected sum of
the payments of `allPay n` with `n ≥ 2` values uniform on `[0, 1]` is `(n - 1) / (n + 1)`:
every bidder pays `β_AP` of its own value, and `E[X ^ n] = 1 / (n + 1)`. -/
theorem integral_allPay_revenue_uniform [Nonempty (Fin n)] (hn : 2 ≤ n)
    (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = volume.restrict (Set.Icc 0 1)) :
    ∫ ω, ∑ i, (allPay n).pay (fun j => allPayUniformBid n (X j ω)) i ∂μ =
      ((n : ℝ) - 1) / (n + 1) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := (continuous_allPayUniformBid n)
  have hint : ∀ j, Integrable (fun ω => allPayUniformBid n (X j ω)) μ := fun j =>
    (integrable_map_measure hc.aestronglyMeasurable (hX j).aemeasurable).1
      (by rw [hlaw j]; exact hc.integrableOn_Icc)
  have hone : ∀ j, ∫ ω, allPayUniformBid n (X j ω) ∂μ = ((n : ℝ) - 1) / n * (1 / (n + 1)) := by
    intro j
    have h := integral_map (μ := μ) (hX j).aemeasurable (f := allPayUniformBid n)
      hc.aestronglyMeasurable
    rw [hlaw j] at h
    rw [← h, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    unfold allPayUniformBid
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, sub_zero]
  simp_rw [sum_allPay_pay]
  rw [integral_finsetSum _ fun j _ => hint j]
  simp_rw [hone]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by linarith
  field_simp

end QuasilinearMechanism

end MathlibExt.GameTheory.MechanismDesign
