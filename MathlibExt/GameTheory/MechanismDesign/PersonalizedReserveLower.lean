/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveRegular
public import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveThreshold
import MathlibExt.GameTheory.MechanismDesign.VirtualWelfare
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The eager reserve auction earns at least its virtual revenue

Fix reserves `r` that are nonnegative for every bidder (`0 ≤ r`), a bidder `i` and rival bids
`b`. Bidder `i`'s winning set `winSet r b i` is the set of own bids `z` with which `i` wins the
eager auction `eagerReserve n r` at `Function.update b i z`. The threshold `eagerThreshold r b i`
is the eager price when bidder `i` bids `bigBid r b i = r i + ∑ j, |b j| + 1`. With `0 ≤ r` that
bid wins (`bigBid_mem_winSet`), every winning bid pays the threshold `τ`
(`price_eq_eagerThreshold`), and `(τ, ∞) ⊆ winSet r b i ⊆ [τ, ∞)` (`Ioi_subset_winSet`,
`winSet_subset_Ici`). A negative reserve can break these readings: for reserves `(-10, 0)` and
bids `(0, 1)`, `bigBid` is `-8` and loses, the threshold is `0`, and bidder `0` wins with the
bid `2` and pays `1`.

For a finite measure `ν` of bidder `i`'s own bid and fixed rivals, the integral of its payment
is `τ` times the real mass `ν.real (winSet r b i)` of the winning set
(`integral_eagerReserve_pay_update`); for a probability law this is the expected payment, and
the mass is the winning probability.

Let bidder `i`'s value law `ν i` be a probability law with no mass on negative values that is
raw-regular (`IsRegular`: its raw revenue curve `Rᵢ` is concave on `(0, 1]`; concavity alone
does not give the support condition), and let `quantilePrice (ν i) 1 ≤ r i`. Against fixed
rivals `b`, the single-bidder threshold inequality `limitAtZero_add_integral_le_mul` bounds the
expected payment below by `limitAtZero Rᵢ + ∫_0^{sᵢ(b)} rightSlope Rᵢ`, where `sᵢ(b)` is the
winning probability (`integral_eagerReserve_pay_update_ge`). For independent values (profile law
`Measure.pi ν`) and an integrable payment of bidder `i`, averaging over profiles `b` drawn from
that law gives the **eager lower virtual-revenue inequality**

`limitAtZero Rᵢ + E_b [∫_0^{winProb ν r b i} rightSlope Rᵢ] ≤ E[payᵢ]`
(`integral_eagerReserve_pay_ge`),

and its quantile form `integral_eagerReserve_pay_ge_quantile`, which uses the eager auction's
own interim allocation. No density, finite mean or attained monopoly price is assumed. The
endpoint term `limitAtZero Rᵢ` can carry the whole bound: for the equal-revenue law the right
slope vanishes. This bound is the eager-auction side of a factor-two comparison after Hartline
and Roughgarden (EC 2009, Theorem 3.7 in §3.2, stated for regular laws with continuous positive
densities on intervals, §2).
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SingleParameter (interimAlloc)

namespace MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve

variable {n : ℕ} [Nonempty (Fin n)] {r : Fin n → ℝ}

/-! ### Winning sets and thresholds -/

/-- Bidder `i`'s winning set against the rival bids `b`: the own bids `z` with which `i` wins
the eager auction with reserves `r` at the profile `Function.update b i z`. The `i`-th entry of
`b` plays no role. -/
def winSet (r b : Fin n → ℝ) (i : Fin n) : Set ℝ := {z | Wins r (Function.update b i z) i}

/-- The bid `r i + ∑ j, |b j| + 1` of bidder `i` against the rival bids `b`. When every reserve
is nonnegative (`0 ≤ r`) it wins (`bigBid_mem_winSet`). With a negative reserve it need not: for
reserves `(-10, 0)` and bids `(0, 1)` it is `-8`, and bidder `0` loses with it. -/
noncomputable def bigBid (r b : Fin n → ℝ) (i : Fin n) : ℝ := r i + ∑ j, |b j| + 1

theorem bigBid_mem_winSet (hr : 0 ≤ r) (b : Fin n → ℝ) (i : Fin n) :
    bigBid r b i ∈ winSet r b i := by
  have hri : 0 ≤ r i := hr i
  have hsum : ∀ j, |b j| ≤ ∑ k, |b k| := fun j =>
    Finset.single_le_sum (f := fun k => |b k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  have hsum0 : 0 ≤ ∑ k, |b k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hsurv : r i ≤ Function.update b i (bigBid r b i) i := by
    rw [Function.update_self, bigBid]; linarith
  refine ⟨⟨i, hsurv⟩, ?_⟩
  apply vickreyWinner_eq_of_forall_lt
  intro j hj
  have hci : filteredBid r (Function.update b i (bigBid r b i)) i = bigBid r b i := by
    unfold filteredBid; rw [ite_eq_left hsurv, Function.update_self]
  rw [hci]
  unfold filteredBid
  rw [Function.update_of_ne hj]
  split
  · have := le_abs_self (b j)
    have := hsum j
    unfold bigBid; linarith
  · unfold bigBid; linarith

/-- **Eager threshold**: the eager price at the profile where bidder `i` bids `bigBid r b i`
against `b`. When every reserve is nonnegative it is the price bidder `i` pays at every winning
bid (`price_eq_eagerThreshold`), and the winning set lies between the open and the closed ray
above it (`Ioi_subset_winSet`, `winSet_subset_Ici`). With a negative reserve it can differ from
that price: for reserves `(-10, 0)` and bids `(0, 1)` the threshold of bidder `0` is `0`, while
its winning bid `2` pays `1`. -/
noncomputable def eagerThreshold (r b : Fin n → ℝ) (i : Fin n) : ℝ :=
  eagerPrice r (Function.update b i (bigBid r b i))

theorem price_eq_eagerThreshold (hr : 0 ≤ r) {b : Fin n → ℝ} {i : Fin n} {z : ℝ}
    (hz : z ∈ winSet r b i) : eagerPrice r (Function.update b i z) = eagerThreshold r b i :=
  price_eq_of_wins hz (bigBid_mem_winSet hr b i)

theorem winSet_subset_Ici (hr : 0 ≤ r) (b : Fin n → ℝ) (i : Fin n) :
    winSet r b i ⊆ Ici (eagerThreshold r b i) := by
  intro z hz
  have h := price_le_bid hr hz
  rw [Function.update_self, price_eq_eagerThreshold hr hz] at h
  exact h

theorem Ioi_subset_winSet (b : Fin n → ℝ) (i : Fin n) (hr : 0 ≤ r) :
    Ioi (eagerThreshold r b i) ⊆ winSet r b i := fun _ hz =>
  (wins_of_price_lt (bigBid_mem_winSet hr b i) hz).1

theorem reserve_le_eagerThreshold (hr : 0 ≤ r) (b : Fin n → ℝ) (i : Fin n) :
    r i ≤ eagerThreshold r b i :=
  reserve_le_price (bigBid_mem_winSet hr b i)

theorem measurableSet_winSet (hr : 0 ≤ r) (b : Fin n → ℝ) (i : Fin n) :
    MeasurableSet (winSet r b i) := by
  have he : winSet r b i =
      Ioi (eagerThreshold r b i) ∪ (winSet r b i ∩ {eagerThreshold r b i}) := by
    ext z
    constructor
    · intro hz
      rcases eq_or_lt_of_le (winSet_subset_Ici hr b i hz) with h | h
      · exact Or.inr ⟨hz, h.symm⟩
      · exact Or.inl h
    · rintro (h | h)
      · exact Ioi_subset_winSet b i hr h
      · exact h.1
  rw [he]
  exact measurableSet_Ioi.union
    ((Set.subsingleton_singleton.anti inter_subset_right).measurableSet)

theorem eagerReserve_pay_update (hr : 0 ≤ r) (b : Fin n → ℝ) (i : Fin n) (z : ℝ) :
    (eagerReserve n r).pay (Function.update b i z) i =
      (winSet r b i).indicator (fun _ => eagerThreshold r b i) z := by
  rw [eagerReserve_pay]
  by_cases hz : z ∈ winSet r b i
  · rw [indicator_of_mem hz]
    have hw : Wins r (Function.update b i z) i := hz
    rw [ite_eq_left hw, price_eq_eagerThreshold hr hz]
  · rw [indicator_of_notMem hz]
    have hw : ¬ Wins r (Function.update b i z) i := hz
    rw [ite_eq_right hw]

/-- **Payment integral against fixed rivals.** Let every reserve be nonnegative and let `ν` be
a finite measure of bidder `i`'s own bid. Against fixed rival bids `b`, the integral of bidder
`i`'s payment is `eagerThreshold r b i` times the real mass `ν.real (winSet r b i)` of the
winning set. For a probability law `ν` this is the expected payment, threshold times winning
probability; under a measure of total mass `2` the mass can be `2`. -/
theorem integral_eagerReserve_pay_update (hr : 0 ≤ r) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (b : Fin n → ℝ) (i : Fin n) :
    ∫ z, (eagerReserve n r).pay (Function.update b i z) i ∂ν =
      eagerThreshold r b i * ν.real (winSet r b i) := by
  simp_rw [eagerReserve_pay_update hr b i]
  rw [integral_indicator_const _ (measurableSet_winSet hr b i), smul_eq_mul, mul_comm]

/-- **Lower bound against fixed rivals.** Let every reserve be nonnegative, let `ν` be a
probability law of bidder `i`'s value with no mass on negative values that is `IsRegular`, and let
`quantilePrice ν 1 ≤ r i`. For fixed rival bids `b`, with `s = ν.real (winSet r b i)` the
winning probability and `R = revenueCurve ν`,
`limitAtZero R + ∫_0^s rightSlope R ≤ ∫ z, payᵢ (Function.update b i z) ∂ν`, the expected payment
of bidder `i` against `b`. The endpoint term `limitAtZero R` can supply the whole bound. -/
theorem integral_eagerReserve_pay_update_ge (hr : 0 ≤ r) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h0 : ν (Iio 0) = 0) (hreg : IsRegular ν) {i : Fin n} (hri : quantilePrice ν 1 ≤ r i)
    (b : Fin n → ℝ) :
    limitAtZero (revenueCurve ν) +
        ∫ q in (0 : ℝ)..ν.real (winSet r b i), rightSlope (revenueCurve ν) q ≤
      ∫ z, (eagerReserve n r).pay (Function.update b i z) i ∂ν := by
  rw [integral_eagerReserve_pay_update hr ν b i]
  refine limitAtZero_add_integral_le_mul h0 hreg (hri.trans (reserve_le_eagerThreshold hr b i))
    ⟨measureReal_nonneg, measureReal_le_one⟩ (fun w hw => ?_)
    (measureReal_mono (winSet_subset_Ici hr b i))
  exact measureReal_mono (fun z hz => Ioi_subset_winSet b i hr (lt_of_lt_of_le hw hz))

/-! ### Integrating over the rivals -/

section Marginal

variable (ν : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]

/-- Bidder `i`'s winning mass against `b`: the real mass `(ν i).real (winSet r b i)` of its
winning set under `ν i`. When `ν i` is a probability law, as in every theorem below, this is
bidder `i`'s winning probability. -/
noncomputable def winProb (r : Fin n → ℝ) (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  (ν i).real (winSet r b i)

theorem measurable_winProb (r : Fin n → ℝ) (i : Fin n) :
    Measurable fun b : Fin n → ℝ => winProb ν r b i := by
  have hE : MeasurableSet {p : (Fin n → ℝ) × ℝ | Wins r (Function.update p.1 i p.2) i} :=
    (measurableSet_wins r i).preimage measurable_update'
  have h := measurable_measure_prodMk_left (ν := ν i) hE
  exact h.ennreal_toReal

omit [Nonempty (Fin n)] in
/-- **Own coordinate inside, rivals outside.** For a product `Measure.pi ν` of probability laws
and a function `g` integrable under it, the integral of `g` equals the average, over profiles `b`
drawn from the product, of the integral of `g (Function.update b i z)` in `z` against `ν i` with
the other coordinates of `b` fixed. The product form matters: for two equal fair binary bids and
the indicator that they agree, the joint integral is `1`, while resampling the first bid
independently gives `1/2`. -/
theorem integral_eq_integral_integral_update_inner (i : Fin n) {g : (Fin n → ℝ) → ℝ}
    (hg : Integrable g (Measure.pi ν)) :
    ∫ t, g t ∂(Measure.pi ν) = ∫ b, (∫ z, g (Function.update b i z) ∂(ν i)) ∂(Measure.pi ν) := by
  have hF : Integrable (fun p : (Fin n → ℝ) × ℝ => g (Function.update p.1 i p.2))
      ((Measure.pi ν).prod (ν i)) :=
    (SingleParameter.measurePreserving_update_pi ν i).integrable_comp_of_integrable hg
  exact (SingleParameter.integral_eq_integral_integral_update ν i hg).trans
    (integral_integral_swap (f := fun b z => g (Function.update b i z)) hF).symm

end Marginal

/-- **Eager lower virtual-revenue inequality** for one bidder. Let every reserve be
nonnegative, let the values be independent with probability laws `ν j` (profile law
`Measure.pi ν`), let bidder `i`'s law give no mass to negative values and be `IsRegular`, let
`quantilePrice (ν i) 1 ≤ r i`, and let bidder `i`'s payment be integrable under `Measure.pi ν`.
With `Rᵢ = revenueCurve (ν i)`,

`limitAtZero Rᵢ + E_b [∫_0^{winProb ν r b i} rightSlope Rᵢ] ≤ E[payᵢ]`,

the lower bound against fixed rivals averaged over profiles `b` drawn from `Measure.pi ν`. -/
theorem integral_eagerReserve_pay_ge (hr : 0 ≤ r) (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] {i : Fin n} (h0 : ν i (Iio 0) = 0)
    (hreg : IsRegular (ν i)) (hri : quantilePrice (ν i) 1 ≤ r i)
    (hint : Integrable (fun t => (eagerReserve n r).pay t i) (Measure.pi ν)) :
    limitAtZero (revenueCurve (ν i)) +
        ∫ b, (∫ q in (0 : ℝ)..winProb ν r b i, rightSlope (revenueCurve (ν i)) q)
          ∂(Measure.pi ν) ≤
      ∫ t, (eagerReserve n r).pay t i ∂(Measure.pi ν) := by
  set R := revenueCurve (ν i) with hR
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ R x := fun x hx => revenueCurve_nonneg_of_mem h0 hx
  set F : ℝ → ℝ := fun s => ∫ q in (0 : ℝ)..s, rightSlope R q with hF
  have hFc : ContinuousOn F (Icc 0 1) := continuousOn_primitive_rightSlope hreg hnn
  have hFp : Continuous (fun s => F (projIcc (0 : ℝ) 1 zero_le_one s)) :=
    hFc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun s => (projIcc (0 : ℝ) 1 zero_le_one s).2)
  have hwin01 : ∀ b, winProb ν r b i ∈ Icc (0 : ℝ) 1 := fun b =>
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hFeq : ∀ b, F (winProb ν r b i) = F (projIcc (0 : ℝ) 1 zero_le_one (winProb ν r b i)) :=
    fun b => by rw [projIcc_of_mem _ (hwin01 b)]
  obtain ⟨C, hC⟩ : ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ‖F s‖ ≤ C := by
    obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hFc.norm
    exact ⟨‖F x‖, fun s hs => hx hs⟩
  have hgint : Integrable (fun b => F (winProb ν r b i)) (Measure.pi ν) := by
    refine Integrable.of_bound ?_ C (ae_of_all _ fun b => hC _ (hwin01 b))
    have hm : Measurable fun b => F (projIcc (0 : ℝ) 1 zero_le_one (winProb ν r b i)) :=
      hFp.measurable.comp (measurable_winProb ν r i)
    have hfun : (fun b => F (winProb ν r b i)) =
        fun b => F (projIcc (0 : ℝ) 1 zero_le_one (winProb ν r b i)) := funext hFeq
    rw [hfun]
    exact hm.aestronglyMeasurable
  rw [integral_eq_integral_integral_update_inner ν i hint]
  have hconst : ∫ _ : Fin n → ℝ, limitAtZero R ∂(Measure.pi ν) = limitAtZero R := by simp
  rw [← hconst, ← integral_add (integrable_const _) hgint]
  have hinner : Integrable (fun b => ∫ z, (eagerReserve n r).pay (Function.update b i z) i ∂(ν i))
      (Measure.pi ν) := by
    have hmp := SingleParameter.measurePreserving_update_pi ν i
    have hF2 : Integrable (fun p : (Fin n → ℝ) × ℝ =>
        (eagerReserve n r).pay (Function.update p.1 i p.2) i) ((Measure.pi ν).prod (ν i)) :=
      hmp.integrable_comp_of_integrable hint
    exact hF2.integral_prod_left
  refine integral_mono (integrable_const _ |>.add hgint) hinner fun b => ?_
  exact integral_eagerReserve_pay_update_ge hr h0 hreg hri b

/-! ### Quantile form -/

theorem mem_winSet_of_le (hr : 0 ≤ r) {b : Fin n → ℝ} {i : Fin n} {z z' : ℝ}
    (hz : z ∈ winSet r b i) (hzz : z ≤ z') : z' ∈ winSet r b i := by
  rcases eq_or_lt_of_le hzz with rfl | h
  · exact hz
  · have hp := price_le_bid hr hz
    rw [Function.update_self] at hp
    exact (wins_of_price_lt hz (lt_of_le_of_lt hp h)).1

theorem eagerReserve_alloc_update (b : Fin n → ℝ) (i : Fin n) (z : ℝ) :
    (eagerReserve n r).alloc (Function.update b i z) i = (winSet r b i).indicator 1 z := by
  rw [eagerReserve_alloc]
  by_cases hz : z ∈ winSet r b i
  · rw [indicator_of_mem hz, ite_eq_left (show Wins r (Function.update b i z) i from hz)]; rfl
  · rw [indicator_of_notMem hz, ite_eq_right (show ¬ Wins r (Function.update b i z) i from hz)]

/-- **Pointwise quantile identification.** Let every reserve be nonnegative, let `ν j` be
probability laws, and let bidder `i`'s law give no mass to negative values. For a quantile
`q ∈ (0, 1]` other than the winning probability `winProb ν r b i`, `q ≤ winProb ν r b i` exactly
when the price `quantilePrice (ν i) q` wins against `b`. -/
theorem le_winProb_iff (hr : 0 ≤ r) (ν : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    {i : Fin n} (h0 : ν i (Iio 0) = 0) {b : Fin n → ℝ} {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1)
    (hne : q ≠ winProb ν r b i) :
    q ≤ winProb ν r b i ↔ quantilePrice (ν i) q ∈ winSet r b i := by
  set τ := eagerThreshold r b i with hτ
  set W := winSet r b i with hW
  constructor
  · intro hle
    have hlt : q < winProb ν r b i := lt_of_le_of_ne hle hne
    have hsτ : winProb ν r b i ≤ acceptProb (ν i) τ :=
      measureReal_mono (winSet_subset_Ici hr b i)
    have hτQ : τ ≤ quantilePrice (ν i) q :=
      le_csSup (bddAbove_setOf_le_acceptProb hq.1) (show q ≤ acceptProb (ν i) τ by linarith)
    rcases eq_or_lt_of_le hτQ with heq | hgt
    · rw [← heq]
      by_contra hτW
      have hsub : W ⊆ Ioi τ := fun z hz => lt_of_le_of_ne (winSet_subset_Ici hr b i hz)
        (fun h => hτW (h ▸ hz))
      have hw : ∀ w, τ < w → acceptProb (ν i) w < q := by
        intro w hw
        by_contra hc
        push Not at hc
        have := le_csSup (bddAbove_setOf_le_acceptProb (μ := ν i) hq.1)
          (show w ∈ {v | q ≤ acceptProb (ν i) v} from hc)
        change w ≤ quantilePrice (ν i) q at this
        linarith
      have hU : Ioi τ = ⋃ k : ℕ, Ici (τ + 1 / ((k : ℝ) + 1)) := by
        ext z
        simp only [mem_Ioi, mem_iUnion, mem_Ici]
        constructor
        · intro hz
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
          exact ⟨k, by linarith⟩
        · rintro ⟨k, hk⟩
          have : 0 < 1 / ((k : ℝ) + 1) := by positivity
          linarith
      have hmono : Monotone fun k : ℕ => Ici (τ + 1 / ((k : ℝ) + 1)) := by
        intro k l hkl
        apply Ici_subset_Ici.mpr
        have : (1 : ℝ) / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.add_le_add_right hkl 1
        linarith
      have hlim := tendsto_measure_iUnion_atTop (μ := ν i) hmono
      rw [← hU] at hlim
      have hIoi : ν i (Ioi τ) ≤ ENNReal.ofReal q := by
        refine le_of_tendsto' hlim fun k => ?_
        have hk : τ < τ + 1 / ((k : ℝ) + 1) := by
          have : 0 < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        change ν i (Ici (τ + 1 / ((k : ℝ) + 1))) ≤ ENNReal.ofReal q
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hw _ hk).le
      have hreal : (ν i).real (Ioi τ) ≤ q := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal hq.1.le hIoi
      have : winProb ν r b i ≤ (ν i).real (Ioi τ) := measureReal_mono hsub
      linarith
    · exact Ioi_subset_winSet b i hr hgt
  · intro hmem
    have hsub : Ici (quantilePrice (ν i) q) ⊆ W := fun z hz => mem_winSet_of_le hr hmem hz
    calc q ≤ acceptProb (ν i) (quantilePrice (ν i) q) := le_acceptProb_quantilePrice h0 hq.2
      _ ≤ winProb ν r b i := measureReal_mono hsub

/-- For a product of probability laws, the eager auction's interim allocation of bidder `i` at a
fixed own report `z` is the probability, over profiles `b` drawn from the product, that `z` wins
against `b`. -/
theorem interimAlloc_eagerReserve (ν : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (i : Fin n) (z : ℝ) :
    interimAlloc (Measure.pi ν) (eagerReserve n r).alloc i z =
      (Measure.pi ν).real {b | z ∈ winSet r b i} := by
  unfold interimAlloc
  simp_rw [eagerReserve_alloc_update]
  have hm : MeasurableSet {b : Fin n → ℝ | z ∈ winSet r b i} :=
    (measurableSet_wins r i).preimage (measurable_update_left)
  rw [← integral_indicator_one hm]
  congr 1

/-- **Eager lower virtual-revenue inequality, quantile form.** Let every reserve be
nonnegative, let the values be independent with probability laws `ν j`, let bidder `i`'s law give
no mass to negative values and be `IsRegular`, let `quantilePrice (ν i) 1 ≤ r i`, and let bidder
`i`'s payment be integrable under `Measure.pi ν`. With `Rᵢ = revenueCurve (ν i)`,

`limitAtZero Rᵢ + ∫_{(0,1]} rightSlope Rᵢ(q) · Qᵢ(quantilePrice (ν i) q) dq ≤ E[payᵢ]`,

where `Qᵢ` is bidder `i`'s interim allocation in this eager auction. The per-bidder upper bound
for an incentive-compatible mechanism has the same form with that mechanism's own interim
allocation, which need not be `Qᵢ`. -/
theorem integral_eagerReserve_pay_ge_quantile (hr : 0 ≤ r) (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] {i : Fin n} (h0 : ν i (Iio 0) = 0)
    (hreg : IsRegular (ν i)) (hri : quantilePrice (ν i) 1 ≤ r i)
    (hint : Integrable (fun t => (eagerReserve n r).pay t i) (Measure.pi ν)) :
    limitAtZero (revenueCurve (ν i)) +
        ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve (ν i)) q *
          interimAlloc (Measure.pi ν) (eagerReserve n r).alloc i (quantilePrice (ν i) q) ≤
      ∫ t, (eagerReserve n r).pay t i ∂(Measure.pi ν) := by
  set R := revenueCurve (ν i) with hR
  set μ := Measure.pi ν with hμ
  set s : (Fin n → ℝ) → ℝ := fun b => winProb ν r b i with hs
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ R x := fun x hx => revenueCurve_nonneg_of_mem h0 hx
  have hRint : IntegrableOn (rightSlope R) (Ioc 0 1) := integrableOn_rightSlope hreg hnn
  have hsm : Measurable s := measurable_winProb ν r i
  have hs01 : ∀ b, s b ∈ Icc (0 : ℝ) 1 := fun b => ⟨measureReal_nonneg, measureReal_le_one⟩
  set lam := volume.restrict (Ioc (0 : ℝ) 1) with hlam
  -- the joint integrand
  set G : (Fin n → ℝ) → ℝ → ℝ := fun b q => rightSlope R q * (Iic (s b)).indicator 1 q with hG
  have hGm : AEStronglyMeasurable (Function.uncurry G) (μ.prod lam) := by
    have h1 : AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ => rightSlope R p.2) (μ.prod lam) :=
      hRint.aestronglyMeasurable.comp_snd
    have h2 : Measurable (fun p : (Fin n → ℝ) × ℝ => (Iic (s p.1)).indicator (1 : ℝ → ℝ) p.2) := by
      have he : (fun p : (Fin n → ℝ) × ℝ => (Iic (s p.1)).indicator (1 : ℝ → ℝ) p.2) =
          {p : (Fin n → ℝ) × ℝ | p.2 ≤ s p.1}.indicator 1 := by
        funext p; by_cases h : p.2 ≤ s p.1 <;> simp [indicator, h]
      rw [he]
      exact measurable_const.indicator (measurableSet_le measurable_snd (hsm.comp measurable_fst))
    exact h1.mul h2.aestronglyMeasurable
  have hGint : Integrable (Function.uncurry G) (μ.prod lam) := by
    have hbound : Integrable (fun p : (Fin n → ℝ) × ℝ => (1 : ℝ) * rightSlope R p.2) (μ.prod lam) :=
      (integrable_const (1 : ℝ)).mul_prod hRint
    refine hbound.mono hGm (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, hG, one_mul, norm_mul]
    have : ‖(Iic (s p.1)).indicator (1 : ℝ → ℝ) p.2‖ ≤ 1 := by
      by_cases h : p.2 ∈ Iic (s p.1) <;> simp [indicator, h]
    calc ‖rightSlope R p.2‖ * ‖(Iic (s p.1)).indicator (1 : ℝ → ℝ) p.2‖
        ≤ ‖rightSlope R p.2‖ * 1 := by gcongr
      _ = ‖rightSlope R p.2‖ := mul_one _
  -- inner integral over quantiles
  have hinner : ∀ b, ∫ q, G b q ∂lam = ∫ q in (0 : ℝ)..s b, rightSlope R q := by
    intro b
    rw [intervalIntegral.integral_of_le (hs01 b).1, hlam]
    have he : (fun q => G b q) = (Iic (s b)).indicator (rightSlope R) := by
      funext q
      simp only [hG, indicator]
      split_ifs <;> simp
    rw [show (∫ q, G b q ∂volume.restrict (Ioc 0 1)) =
        ∫ q in Ioc 0 1, (Iic (s b)).indicator (rightSlope R) q by rw [← he]]
    rw [setIntegral_indicator measurableSet_Iic]
    have hset : Ioc (0 : ℝ) 1 ∩ Iic (s b) = Ioc 0 (s b) := by
      ext q
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans (hs01 b).2⟩, h2⟩
    rw [hset]
  -- swap
  have hswap := integral_integral_swap hGint
  have hlhs : ∫ b, (∫ q in (0 : ℝ)..s b, rightSlope R q) ∂μ = ∫ b, ∫ q, G b q ∂lam ∂μ :=
    integral_congr_ae (ae_of_all _ fun b => (hinner b).symm)
  -- the a.e. identification in `q`
  have hcount := Measure.countable_meas_level_set_pos (μ := μ) hsm
  have hae : ∀ᵐ q ∂lam, ∫ b, G b q ∂μ = rightSlope R q *
      interimAlloc μ (eagerReserve n r).alloc i (quantilePrice (ν i) q) := by
    have hnull : ∀ᵐ q ∂(volume : Measure ℝ), q ∉ {t : ℝ | 0 < μ {b | s b = t}} :=
      measure_eq_zero_iff_ae_notMem.mp (hcount.measure_zero volume)
    filter_upwards [ae_restrict_of_ae hnull, ae_restrict_mem measurableSet_Ioc] with q hq hq01
    simp only [not_lt, nonpos_iff_eq_zero] at hq
    rw [interimAlloc_eagerReserve ν i]
    simp only [hG]
    rw [integral_const_mul]
    congr 1
    have hm1 : MeasurableSet {b : Fin n → ℝ | q ≤ s b} := measurableSet_le measurable_const hsm
    have he1 : (fun b => (Iic (s b)).indicator (1 : ℝ → ℝ) q) = {b | q ≤ s b}.indicator 1 := by
      funext b; by_cases h : q ≤ s b <;> simp [indicator, h]
    rw [he1, integral_indicator_one hm1]
    apply measureReal_congr
    have hne : ∀ b, s b ≠ q → (q ≤ s b ↔ quantilePrice (ν i) q ∈ winSet r b i) :=
      fun b hb => le_winProb_iff hr ν h0 hq01 (fun h => hb h.symm)
    refine ae_eq_set.mpr ⟨measure_mono_null (fun b hb => ?_) hq,
      measure_mono_null (fun b hb => ?_) hq⟩
    · by_contra hbq
      exact hb.2 ((hne b hbq).mp hb.1)
    · by_contra hbq
      exact hb.2 ((hne b hbq).mpr hb.1)
  have hrhs : ∫ q, ∫ b, G b q ∂μ ∂lam = ∫ q in Ioc (0 : ℝ) 1, rightSlope R q *
      interimAlloc μ (eagerReserve n r).alloc i (quantilePrice (ν i) q) :=
    integral_congr_ae hae
  have hmain := integral_eagerReserve_pay_ge hr ν h0 hreg hri hint
  rw [hlhs, hswap, hrhs] at hmain
  exact hmain

end MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
