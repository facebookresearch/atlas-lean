/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice
public import MathlibExt.GameTheory.MechanismDesign.PersonalizedSequentialPostedPrice


/-!
# Expected revenue of sequential posted prices, and the pricing benchmarks

Bidders `Fin n` have independent values with marginal probability laws `μ i`, so the value
profile has the product law `Measure.pi μ`. The expected revenue of the sequential posted-price
mechanism `sequentialPostedPrice σ p` is the integral of its total payment,
`sequentialPostedPriceRevenue μ σ p`. Bidder `i` buys exactly when its value is at least `p i`
and every bidder offered before it has a value below its own price, a box in `ℝ^n`, so

  `sequentialPostedPriceRevenue μ σ p
    = ∑ i, p i * (μ i(Ici (p i)) * ∏ j offered before i, μ j(Iio (p j)))`

(`sequentialPostedPriceRevenue_eq`). Ties buy, so the factor of the buyer is the closed upper
tail and the factors of the earlier bidders are strict lower tails.

The definitions accept arbitrary measures `μ i`; they are expected revenues only when every
`μ i` is a probability measure (`IsProbabilityMeasure`), which is the hypothesis of the product
formula and of integrability. The comparisons of the benchmarks need no hypothesis on `μ`,
because a common price earns the anonymous receipt at every value profile; they compare
expected revenues when the marginals are probability laws.

The benchmarks are suprema of expected revenue over the nonnegative parameters (Alaei,
Hartline, Niazadeh, Pountourakis and Yuan 2019, §2; Jin, Lu, Tang and Xiao, §2):
`anonymousPricingBenchmark μ` over common prices `p ≥ 0`, `sequentialPostedPriceBenchmarkAt μ σ`
over price vectors `p ≥ 0` for the fixed order `σ`, and `sequentialPostedPriceBenchmark μ` over
orders and price vectors together. They are suprema in `ℝ≥0∞` of `ENNReal.ofReal` of the
revenues, which are nonnegative, so an unbounded family of revenues has supremum `⊤` rather
than the junk value of `sSup` on `ℝ`; `anonymousPricingBenchmark_eq`,
`sequentialPostedPriceBenchmarkAt_eq` and `sequentialPostedPriceBenchmark_eq` give each
benchmark as `ENNReal.ofReal` of the real supremum when the revenues are bounded above and as
`⊤` otherwise.

## Main results

* `sequentialPostedPriceRevenue_eq`: the product formula above, for probability marginals.
* `integrable_sum_pay_sequentialPostedPrice`: for probability marginals the total payment is
  integrable, so the revenue is a genuine expectation; `sequentialPostedPriceRevenue_nonneg`:
  it is nonnegative for nonnegative prices.
* `sequentialPostedPriceRevenue_const`: in every order the common price `p` earns exactly the
  expected anonymous receipt `∫ v, anonymousReceipt p v ∂Measure.pi μ`, and
  `sequentialPostedPriceRevenue_const_eq` gives it as `p * (1 - ∏ i, μ i(Iio p))` for
  probability marginals.
* `anonymousPricingBenchmark_le_sequentialPostedPriceBenchmarkAt` and
  `anonymousPricingBenchmark_le_sequentialPostedPriceBenchmark`: anonymous pricing earns at
  most what sequential posted prices earn, in every fixed order.

## References

* S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, "Optimal auctions vs.
  anonymous pricing", *Games and Economic Behavior* 118 (2019), 494–510, §2.
* Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
  *SIAM Journal on Computing*, doi:10.1137/19M126178X; §2 of the author version,
  arXiv:1804.00480v2 (2020).
-/

@[expose] public section

open Set MeasureTheory Finset
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

section Supremum

/-! Private facts about a supremum `⨆ a ∈ S, ENNReal.ofReal (R a)` of real revenues. -/

variable {α β : Type*}

private theorem ofReal_le_iSup {S : Set α} {R : α → ℝ} {a : α} (ha : a ∈ S) :
    ENNReal.ofReal (R a) ≤ ⨆ a ∈ S, ENNReal.ofReal (R a) :=
  le_iSup₂_of_le a ha le_rfl

private theorem iSup_le_of_forall_exists {S : Set α} {T : Set β} {R : α → ℝ}
    {R' : β → ℝ} (h : ∀ a ∈ S, ∃ b ∈ T, R a ≤ R' b) :
    ⨆ a ∈ S, ENNReal.ofReal (R a) ≤ ⨆ b ∈ T, ENNReal.ofReal (R' b) :=
  iSup₂_le fun a ha =>
    let ⟨_, hb, hle⟩ := h a ha
    (ENNReal.ofReal_le_ofReal hle).trans (ofReal_le_iSup hb)

private theorem iSup_ofReal_eq_top {S : Set α} {R : α → ℝ} (h : ¬ BddAbove (R '' S)) :
    ⨆ a ∈ S, ENNReal.ofReal (R a) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := not_bddAbove_iff.mp h r
  calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (R a) := ENNReal.ofReal_le_ofReal hlt.le
    _ ≤ ⨆ a ∈ S, ENNReal.ofReal (R a) := ofReal_le_iSup ha

private theorem iSup_ofReal_eq_ofReal_sSup {S : Set α} {R : α → ℝ} (hne : S.Nonempty)
    (hbdd : BddAbove (R '' S)) :
    ⨆ a ∈ S, ENNReal.ofReal (R a) = ENNReal.ofReal (sSup (R '' S)) := by
  have hle : ⨆ a ∈ S, ENNReal.ofReal (R a) ≤ ENNReal.ofReal (sSup (R '' S)) :=
    iSup₂_le fun a ha => ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨a, ha, rfl⟩)
  refine le_antisymm hle ?_
  have hne_top : ⨆ a ∈ S, ENNReal.ofReal (R a) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [ENNReal.ofReal_le_iff_le_toReal hne_top]
  refine csSup_le (hne.image R) ?_
  rintro _ ⟨a, ha, rfl⟩
  calc R a ≤ (ENNReal.ofReal (R a)).toReal := by
        rw [ENNReal.toReal_ofReal']
        exact le_max_left _ _
    _ ≤ (⨆ a ∈ S, ENNReal.ofReal (R a)).toReal :=
        ENNReal.toReal_mono hne_top (ofReal_le_iSup ha)

private theorem iSup_ofReal_lt_top_iff {S : Set α} {R : α → ℝ} (hne : S.Nonempty) :
    ⨆ a ∈ S, ENNReal.ofReal (R a) < ⊤ ↔ BddAbove (R '' S) := by
  refine ⟨fun h => ?_, fun hbdd => ?_⟩
  · by_contra hb
    exact absurd (iSup_ofReal_eq_top hb) h.ne
  · rw [iSup_ofReal_eq_ofReal_sSup hne hbdd]
    exact ENNReal.ofReal_lt_top

end Supremum

variable {n : ℕ}

section Boxes

/-- **The buying event is a box.** Bidder `i` is the first acceptor at `b` iff `b i ≥ p i`,
`b j < p j` for each bidder `j` offered before `i`, and the other coordinates are free. -/
theorem setOf_isFirstAcceptor_eq_pi (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) (i : Fin n) :
    {b | IsFirstAcceptor σ p b i} = Set.univ.pi fun j =>
      if j = i then Ici (p i) else if σ.symm j < σ.symm i then Iio (p j) else univ := by
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, IsFirstAcceptor]
  constructor
  · rintro ⟨hi, hE⟩ j
    by_cases hj : j = i
    · subst hj
      simpa using hi
    · by_cases he : σ.symm j < σ.symm i
      · simpa [hj, he] using hE j he
      · simp [hj, he]
  · intro h
    refine ⟨by simpa using h i, fun j hj => ?_⟩
    have hji : j ≠ i := fun e => lt_irrefl _ (e ▸ hj)
    simpa [hji, hj] using h j

/-- The buying event of each bidder is measurable. -/
theorem measurableSet_setOf_isFirstAcceptor (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) : MeasurableSet {b | IsFirstAcceptor σ p b i} := by
  rw [setOf_isFirstAcceptor_eq_pi]
  refine MeasurableSet.univ_pi fun j => ?_
  split_ifs
  · exact measurableSet_Ici
  · exact measurableSet_Iio
  · exact MeasurableSet.univ

/-- Each payment is the price on the buying event and `0` off it. -/
theorem sequentialPostedPrice_pay_eq_indicator (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) :
    (fun b => (sequentialPostedPrice σ p).pay b i) =
      {b | IsFirstAcceptor σ p b i}.indicator fun _ => p i := by
  classical
  funext b
  rw [sequentialPostedPrice_pay]
  by_cases h : IsFirstAcceptor σ p b i
  · rw [ite_eq_left h, Set.indicator_of_mem (show b ∈ {b | IsFirstAcceptor σ p b i} from h)]
  · rw [ite_eq_right h, Set.indicator_of_notMem (show b ∉ {b | IsFirstAcceptor σ p b i} from h)]

/-- Each payment is a measurable function of the bids. -/
theorem measurable_sequentialPostedPrice_pay (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) : Measurable fun b => (sequentialPostedPrice σ p).pay b i := by
  rw [sequentialPostedPrice_pay_eq_indicator]
  exact measurable_const.indicator (measurableSet_setOf_isFirstAcceptor σ p i)

end Boxes

section Revenue

variable (μ : Fin n → Measure ℝ)

/-- **Expected revenue of a sequential posted-price mechanism** at independent values with
marginal laws `μ`: the integral of the total payment of `sequentialPostedPrice σ p` under the
product law `Measure.pi μ`. It is an expected revenue when every `μ i` is a probability
measure; for other measures it is only this integral. -/
noncomputable def sequentialPostedPriceRevenue (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) : ℝ :=
  ∫ b, ∑ i, (sequentialPostedPrice σ p).pay b i ∂Measure.pi μ

/-- With nonnegative prices the revenue integral is nonnegative, for all measures `μ`. -/
theorem sequentialPostedPriceRevenue_nonneg (σ : Equiv.Perm (Fin n)) {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) : 0 ≤ sequentialPostedPriceRevenue μ σ p :=
  integral_nonneg fun b =>
    Finset.sum_nonneg fun i _ => sequentialPostedPrice_pay_nonneg σ p hp b i

/-- In every order the revenue integral for a common price equals the integral of the anonymous
receipt. The integrands agree at every profile by `sum_pay_sequentialPostedPrice_const`. -/
theorem sequentialPostedPriceRevenue_const (σ : Equiv.Perm (Fin n)) (p : ℝ) :
    sequentialPostedPriceRevenue μ σ (fun _ => p) = ∫ v, anonymousReceipt p v ∂Measure.pi μ := by
  unfold sequentialPostedPriceRevenue
  congr 1
  funext b
  rw [sum_pay_sequentialPostedPrice_const, anonymousReceipt]
  congr

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- Each payment is integrable under the product of marginal probability laws: it is measurable
and takes only the values `0` and `p i`, even when the offer is negative. -/
theorem integrable_sequentialPostedPrice_pay (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) : Integrable (fun b => (sequentialPostedPrice σ p).pay b i) (Measure.pi μ) := by
  rw [sequentialPostedPrice_pay_eq_indicator]
  exact (integrable_const (p i)).indicator (measurableSet_setOf_isFirstAcceptor σ p i)

/-- The total payment is integrable under the product of probability laws. -/
theorem integrable_sum_pay_sequentialPostedPrice (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    Integrable (fun b => ∑ i, (sequentialPostedPrice σ p).pay b i) (Measure.pi μ) :=
  integrable_finsetSum _ fun i _ => integrable_sequentialPostedPrice_pay μ σ p i

/-- **Probability that bidder `i` buys.** At a product of probability laws it is
`μ i(Ici (p i))` times the product of `μ j(Iio (p j))` over the bidders `j` offered before
`i`. -/
theorem measureReal_setOf_isFirstAcceptor (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) :
    (Measure.pi μ).real {b | IsFirstAcceptor σ p b i} =
      (μ i).real (Ici (p i)) *
        ∏ j ∈ univ.filter (fun j => σ.symm j < σ.symm i), (μ j).real (Iio (p j)) := by
  classical
  set t : Fin n → Set ℝ := fun j =>
    if j = i then Ici (p i) else if σ.symm j < σ.symm i then Iio (p j) else univ with ht
  have hpi : (Measure.pi μ).real {b | IsFirstAcceptor σ p b i} = ∏ j, (μ j).real (t j) := by
    rw [setOf_isFirstAcceptor_eq_pi, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  have hti : t i = Ici (p i) := by simp [t]
  rw [hpi, ← Finset.mul_prod_erase univ _ (mem_univ i), hti]
  congr 1
  have hsub : univ.filter (fun j => σ.symm j < σ.symm i) ⊆ univ.erase i := by
    intro j hj
    have he := (mem_filter.mp hj).2
    exact mem_erase.mpr ⟨fun e => lt_irrefl _ (e ▸ he), mem_univ j⟩
  rw [← Finset.prod_subset hsub fun j hj hnot => ?_]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have he := (mem_filter.mp hj).2
    have hji : j ≠ i := fun e => lt_irrefl _ (e ▸ he)
    simp [t, hji, he]
  · have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have he : ¬ σ.symm j < σ.symm i := fun he => hnot (mem_filter.mpr ⟨mem_univ j, he⟩)
    simp [t, hji, he]

/-- **Expected revenue with independent marginal probability laws and any fixed order.** Sum over
bidders `i` the price `p i` times the probability that `v i ≥ p i`, times the product of the
probabilities that `v j < p j` for each bidder `j` offered before `i`. -/
theorem sequentialPostedPriceRevenue_eq (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    sequentialPostedPriceRevenue μ σ p =
      ∑ i, p i * ((μ i).real (Ici (p i)) *
        ∏ j ∈ univ.filter (fun j => σ.symm j < σ.symm i), (μ j).real (Iio (p j))) := by
  unfold sequentialPostedPriceRevenue
  rw [integral_finsetSum _ fun i _ => integrable_sequentialPostedPrice_pay μ σ p i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sequentialPostedPrice_pay_eq_indicator,
    integral_indicator_const _ (measurableSet_setOf_isFirstAcceptor σ p i), smul_eq_mul,
    measureReal_setOf_isFirstAcceptor, mul_comm]

/-- For independent marginal probability laws, the expected revenue of a common price `p` is
`p * (1 - ∏ i, μ i(Iio p))` in any order. -/
theorem sequentialPostedPriceRevenue_const_eq (σ : Equiv.Perm (Fin n)) (p : ℝ) :
    sequentialPostedPriceRevenue μ σ (fun _ => p) = p * (1 - ∏ i, (μ i).real (Iio p)) := by
  rw [sequentialPostedPriceRevenue_const, expectedAnonymousRevenue_eq]

end Revenue

section Benchmarks

variable (μ : Fin n → Measure ℝ)

/-- **Anonymous pricing benchmark.** The supremum in `ℝ≥0∞` over common prices `p ≥ 0` of the
anonymous receipt integrated against `Measure.pi μ`; the best expected anonymous-pricing
revenue when every `μ i` is a probability law. -/
noncomputable def anonymousPricingBenchmark : ℝ≥0∞ :=
  ⨆ p ∈ Ici (0 : ℝ), ENNReal.ofReal (∫ v, anonymousReceipt p v ∂Measure.pi μ)

/-- **Sequential posted-price benchmark for a fixed order** `σ`: the supremum in `ℝ≥0∞` over
nonnegative price vectors of `sequentialPostedPriceRevenue μ σ`; the best expected revenue in
the order `σ` when every `μ i` is a probability law. -/
noncomputable def sequentialPostedPriceBenchmarkAt (σ : Equiv.Perm (Fin n)) : ℝ≥0∞ :=
  ⨆ p ∈ {p : Fin n → ℝ | ∀ i, 0 ≤ p i}, ENNReal.ofReal (sequentialPostedPriceRevenue μ σ p)

/-- **Sequential posted-price benchmark**: the supremum in `ℝ≥0∞` over orders and nonnegative
price vectors together; the best expected sequential posted-price revenue when every `μ i` is a
probability law. -/
noncomputable def sequentialPostedPriceBenchmark : ℝ≥0∞ :=
  ⨆ x ∈ (univ : Set (Equiv.Perm (Fin n))) ×ˢ {p : Fin n → ℝ | ∀ i, 0 ≤ p i},
    ENNReal.ofReal (sequentialPostedPriceRevenue μ x.1 x.2)

/-- A fixed order's benchmark is below the benchmark over all orders. -/
theorem sequentialPostedPriceBenchmarkAt_le (σ : Equiv.Perm (Fin n)) :
    sequentialPostedPriceBenchmarkAt μ σ ≤ sequentialPostedPriceBenchmark μ :=
  iSup_le_of_forall_exists (R' := fun x : Equiv.Perm (Fin n) × (Fin n → ℝ) =>
      sequentialPostedPriceRevenue μ x.1 x.2)
    fun p hp => ⟨(σ, p), ⟨mem_univ σ, hp⟩, le_rfl⟩

open Classical in
/-- **The anonymous pricing benchmark is a real supremum when bounded**: if the integrated
receipts at prices `p ≥ 0` are bounded above, the benchmark is `ENNReal.ofReal` of their real
supremum, and otherwise it is `⊤`. -/
theorem anonymousPricingBenchmark_eq :
    anonymousPricingBenchmark μ =
      if BddAbove ((fun p => ∫ v, anonymousReceipt p v ∂Measure.pi μ) '' Ici 0) then
        ENNReal.ofReal (sSup ((fun p => ∫ v, anonymousReceipt p v ∂Measure.pi μ) '' Ici 0))
      else ⊤ := by
  split_ifs with h
  · exact iSup_ofReal_eq_ofReal_sSup nonempty_Ici h
  · exact iSup_ofReal_eq_top h

/-- The anonymous pricing benchmark is finite iff the integrated receipts at prices `p ≥ 0` are
bounded above. -/
theorem anonymousPricingBenchmark_lt_top_iff :
    anonymousPricingBenchmark μ < ⊤ ↔
      BddAbove ((fun p => ∫ v, anonymousReceipt p v ∂Measure.pi μ) '' Ici 0) :=
  iSup_ofReal_lt_top_iff nonempty_Ici

open Classical in
/-- **The fixed-order benchmark is a real supremum when bounded**, and `⊤` otherwise. -/
theorem sequentialPostedPriceBenchmarkAt_eq (σ : Equiv.Perm (Fin n)) :
    sequentialPostedPriceBenchmarkAt μ σ =
      if BddAbove (sequentialPostedPriceRevenue μ σ '' {p | ∀ i, 0 ≤ p i}) then
        ENNReal.ofReal (sSup (sequentialPostedPriceRevenue μ σ '' {p | ∀ i, 0 ≤ p i}))
      else ⊤ := by
  split_ifs with h
  · exact iSup_ofReal_eq_ofReal_sSup ⟨0, fun _ => le_rfl⟩ h
  · exact iSup_ofReal_eq_top h

open Classical in
/-- **The benchmark over all orders is a real supremum when bounded**, and `⊤` otherwise. -/
theorem sequentialPostedPriceBenchmark_eq :
    sequentialPostedPriceBenchmark μ =
      if BddAbove ((fun x : Equiv.Perm (Fin n) × (Fin n → ℝ) =>
          sequentialPostedPriceRevenue μ x.1 x.2) '' (univ ×ˢ {p | ∀ i, 0 ≤ p i})) then
        ENNReal.ofReal (sSup ((fun x : Equiv.Perm (Fin n) × (Fin n → ℝ) =>
          sequentialPostedPriceRevenue μ x.1 x.2) '' (univ ×ˢ {p | ∀ i, 0 ≤ p i})))
      else ⊤ := by
  split_ifs with h
  · exact iSup_ofReal_eq_ofReal_sSup ⟨(1, 0), mem_univ _, fun _ => le_rfl⟩ h
  · exact iSup_ofReal_eq_top h

/-- Each nonnegative price vector's revenue is below the fixed-order benchmark. -/
theorem ofReal_sequentialPostedPriceRevenue_le_benchmarkAt (σ : Equiv.Perm (Fin n))
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ENNReal.ofReal (sequentialPostedPriceRevenue μ σ p) ≤ sequentialPostedPriceBenchmarkAt μ σ :=
  ofReal_le_iSup (R := sequentialPostedPriceRevenue μ σ) hp

/-- Each common price `p ≥ 0`'s integrated receipt is below the anonymous pricing
benchmark. -/
theorem ofReal_integral_anonymousReceipt_le_benchmark {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (∫ v, anonymousReceipt p v ∂Measure.pi μ) ≤ anonymousPricingBenchmark μ :=
  ofReal_le_iSup (R := fun p => ∫ v, anonymousReceipt p v ∂Measure.pi μ) (mem_Ici.mpr hp)

/-- The anonymous pricing benchmark is at most `c` iff every common price `p ≥ 0` earns at
most `c`. -/
theorem anonymousPricingBenchmark_le_iff {c : ℝ≥0∞} :
    anonymousPricingBenchmark μ ≤ c ↔
      ∀ p, 0 ≤ p → ENNReal.ofReal (∫ v, anonymousReceipt p v ∂Measure.pi μ) ≤ c :=
  iSup₂_le_iff

/-- **Anonymous pricing is dominated in every fixed order**: each common price `p ≥ 0` is
matched by the constant price vector, which earns exactly the same revenue integral
(`sequentialPostedPriceRevenue_const`). The inequality holds for all marginal measures `μ`;
it compares expected revenues when they are probability laws. -/
theorem anonymousPricingBenchmark_le_sequentialPostedPriceBenchmarkAt
    (σ : Equiv.Perm (Fin n)) :
    anonymousPricingBenchmark μ ≤ sequentialPostedPriceBenchmarkAt μ σ :=
  iSup_le_of_forall_exists (R := fun p => ∫ v, anonymousReceipt p v ∂Measure.pi μ)
    (R' := sequentialPostedPriceRevenue μ σ) fun p hp =>
    ⟨fun _ => p, fun _ => hp, (sequentialPostedPriceRevenue_const μ σ p).ge⟩

/-- **Anonymous pricing is dominated by sequential posted prices**, for all marginal measures
`μ`; for probability laws, the best expected anonymous-pricing revenue is at most the best
expected sequential posted-price revenue. -/
theorem anonymousPricingBenchmark_le_sequentialPostedPriceBenchmark :
    anonymousPricingBenchmark μ ≤ sequentialPostedPriceBenchmark μ :=
  (anonymousPricingBenchmark_le_sequentialPostedPriceBenchmarkAt μ 1).trans
    (sequentialPostedPriceBenchmarkAt_le μ 1)

end Benchmarks

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
