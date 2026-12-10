/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.EqualRevenueTriangularAuction
public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFour
public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThree

@[expose] public section

/-! # Optimal revenue in Jin et al.'s three- and four-buyer instances

Jin, Lu, Tang and Xiao report `OPT ≈ 2.1596` for their four-buyer instance and `OPT ≈ 2.1361`
for their three-buyer instance. Both instances are one equal-revenue buyer `TRI(∞)` followed by
finite triangular and point-mass buyers with descending tops, so the equal-revenue extension of
their Lemma 1 (`isLUB_equalRevenue_cons_optimalRevenue`) applies. This file supplies its
witnesses for the actual laws and identifies the supremum with the closed forms used earlier:

* `isEqualRevenueLaw_triangularInfLaw`: `TRI(∞)` is an equal-revenue law of scale `1`;
* `jinFourTail_isFiniteTriangularLawWith`, `jinThreeTail_isFiniteTriangularLawWith`: the other
  buyers are finite triangular laws with the published tops, descending;
* `jinFour_isLUB_optimalRevenue`, `jinThree_isLUB_optimalRevenue`: over all Bayesian
  incentive-compatible, interim individually rational mechanisms with integrable payments
  (`IsBayesianAdmissible`), the least upper bound of expected revenue is exactly `jinFourSPM`,
  respectively `jinThreeSPM`, bracketed in `(2.15955, 2.15965)` and `(2.13605, 2.13615)`;
* `jinFour_offers_isBayesianAdmissible`, `jinThree_offers_isBayesianAdmissible`: the offers in
  index order at finite prices `N, v₁, …` are such mechanisms; they earn `N / (N + 1)` times the
  supremum, so they approach it without any one of them reaching it;
* `jinFour_optimal_ratio_mem`, `jinThree_optimal_ratio_mem`: every admissible mechanism earns at
  most `2.1597`, respectively `2.13615`, times the anonymous reserve benchmark, while some earn
  more than `2.155`, respectively `2.132`, times it.

The optimum here is a least upper bound over the admissible class: every admissible mechanism
earns at most it, and whether some admissible mechanism attains it is not established here. The
ratio intervals are verified bounds only, with no rounding claim: they use the candidate-reserve
revenue as a lower bound on the anonymous reserve benchmark, and that the best reserve is a
candidate (Jin et al., Lemma 9) is not proved here.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X; §5, Lemma 1 and the proof of Theorem 3 of
the author version, arXiv:1804.00480v2 (2020).
-/

open Set MeasureTheory Filter
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- `TRI(∞)` is the equal-revenue law of scale `1`: a price `p ≥ 0` sells with probability
`1 / (p + 1)`. -/
theorem isEqualRevenueLaw_triangularInfLaw : IsEqualRevenueLaw triangularInfLaw 1 where
  isProbabilityMeasure := inferInstance
  c_pos := one_pos
  measure_Iio_zero := by
    rw [← ofReal_measureReal, triangularInfLaw_real_Iio_of_nonpos le_rfl, ENNReal.ofReal_zero]
  acceptProb_eq p hp := triangularInfLaw_real_Ici hp

/-- Ordering the first buyer first and the rest as before is the identity order. -/
theorem consOrder_one {n : ℕ} : consOrder (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i
  induction i using Fin.cases <;> rfl

/-! ## The four-buyer instance -/

/-- In the four-buyer instance, the finite buyers’ value laws, in order, are the triangular laws
with parameters `jinFourθ₁` and `jinFourθ₂`, followed by the point mass at `7231/10000`. -/
noncomputable def jinFourTail : Fin 3 → Measure ℝ :=
  ![triLaw jinFourθ₁, triLaw jinFourθ₂, Measure.dirac (7231 / 10000)]

/-- The finite buyers’ top values in the four-buyer instance, in index order, are
`(1157/625, 97/100, 7231/10000)`. -/
noncomputable def jinFourTops : Fin 3 → ℝ := ![1157 / 625, 97 / 100, 7231 / 10000]

/-- In the four-buyer instance the finite buyers’ top-atom probabilities, in index order, are
`(r₁/(v₁+r₁), r₂/(v₂+r₂), 1)`, where `(v₁, r₁)` are the top and scale of `jinFourθ₁` and `(v₂, r₂)`
are those of `jinFourθ₂`. -/
noncomputable def jinFourTopQuantiles : Fin 3 → ℝ :=
  ![jinFourθ₁.r / (jinFourθ₁.v + jinFourθ₁.r), jinFourθ₂.r / (jinFourθ₂.v + jinFourθ₂.r), 1]

instance (i : Fin 3) : IsProbabilityMeasure (jinFourTail i) := by
  fin_cases i
  · change IsProbabilityMeasure (triLaw jinFourθ₁); infer_instance
  · change IsProbabilityMeasure (triLaw jinFourθ₂); infer_instance
  · change IsProbabilityMeasure (Measure.dirac (7231 / 10000 : ℝ)); infer_instance

/-- The four-buyer law vector `jinFourLaws` is `Fin.cons triangularInfLaw jinFourTail`. -/
theorem jinFourLaws_eq_cons : jinFourLaws = Fin.cons triangularInfLaw jinFourTail := rfl

/-- Each finite buyer `jinFourTail i` (`i : Fin 3`) satisfies `IsFiniteTriangularLawWith` with
top `jinFourTops i` and top quantile `jinFourTopQuantiles i`. -/
theorem jinFourTail_isFiniteTriangularLawWith (i : Fin 3) :
    IsFiniteTriangularLawWith (jinFourTail i) (jinFourTops i) (jinFourTopQuantiles i) := by
  fin_cases i
  · exact IsFiniteTriangularLawWith.tri jinFourθ₁
  · exact IsFiniteTriangularLawWith.tri jinFourθ₂
  · exact IsFiniteTriangularLawWith.dirac (by norm_num)

/-- The three finite buyer tops `jinFourTops` of the four-buyer instance are in nonincreasing
order (`Antitone (jinFourTops ∘ 1)`). -/
theorem jinFourTops_antitone : Antitone (jinFourTops ∘ (1 : Equiv.Perm (Fin 3))) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [jinFourTops, Fin.le_def] <;> norm_num

/-- The supremum identified with the closed form: `1 + SPM(tail) = jinFourSPM`. -/
theorem one_add_jinFourTail_revenue :
    1 + sequentialPostedPriceRevenue jinFourTail 1 jinFourTops = jinFourSPM := by
  have h1 := sequentialPostedPriceRevenue_equalRevenue_cons isEqualRevenueLaw_triangularInfLaw
    jinFourTail 1 jinFourTops zero_le_one
  rw [consOrder_one] at h1
  have h2 := jinFour_offerRevenue (N := 1) zero_le_one
  rw [show jinFourOffers 1 = Fin.cons 1 jinFourTops from rfl, jinFourLaws_eq_cons, h1] at h2
  linarith

/-- **Optimal revenue in the four-buyer instance.** Over all mechanisms `(p, x)` satisfying
`IsBayesianAdmissible jinFourLaws p x`, the least upper bound of expected total payments `∫ t, ∑
j, x t j ∂Measure.pi jinFourLaws` is `jinFourSPM`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM J. Comput.* 49(5) (2020), 927–958 (doi:10.1137/19M126178X); arXiv:1804.00480v2, §5, Lemma
1 and Theorem 3. -/
theorem jinFour_isLUB_optimalRevenue :
    IsLUB {R | ∃ p x, IsBayesianAdmissible jinFourLaws p x ∧
        ∫ t, ∑ j, x t j ∂Measure.pi jinFourLaws = R} jinFourSPM := by
  have h := isLUB_equalRevenue_cons_optimalRevenue isEqualRevenueLaw_triangularInfLaw jinFourTail
    jinFourTail_isFiniteTriangularLawWith jinFourTops_antitone
  rw [one_add_jinFourTail_revenue] at h
  exact h

/-- For any `N ≥ 0`, the sequential posted-price mechanism `sequentialPostedPrice 1
(jinFourOffers N)` satisfies `IsBayesianAdmissible jinFourLaws`. -/
theorem jinFour_offers_isBayesianAdmissible {N : ℝ} (hN : 0 ≤ N) :
    IsBayesianAdmissible jinFourLaws (sequentialPostedPrice 1 (jinFourOffers N)).alloc
      (sequentialPostedPrice 1 (jinFourOffers N)).pay := by
  refine sequentialPostedPrice_isBayesianAdmissible jinFourLaws (fun i => ?_) 1 fun i => ?_
  · fin_cases i
    · exact isEqualRevenueLaw_triangularInfLaw.measure_Iio_zero
    · exact (jinFourTail_isFiniteTriangularLawWith 0).measure_Iio_zero
    · exact (jinFourTail_isFiniteTriangularLawWith 1).measure_Iio_zero
    · exact (jinFourTail_isFiniteTriangularLawWith 2).measure_Iio_zero
  · fin_cases i <;> simp [jinFourOffers, hN] <;> norm_num

/-- For any `N ≥ 0`, the expected payment `N / (N + 1) * jinFourSPM` belongs to the set of
`IsBayesianAdmissible jinFourLaws` expected revenues and is strictly less than `jinFourSPM`. -/
theorem jinFour_offers_mem_optimalRevenue {N : ℝ} (hN : 0 ≤ N) :
    N / (N + 1) * jinFourSPM ∈ {R | ∃ p x, IsBayesianAdmissible jinFourLaws p x ∧
        ∫ t, ∑ j, x t j ∂Measure.pi jinFourLaws = R} ∧
      N / (N + 1) * jinFourSPM < jinFourSPM :=
  ⟨⟨_, _, jinFour_offers_isBayesianAdmissible hN, jinFour_offerRevenue hN⟩,
    (jinFour_offerRevenue hN).symm ▸ jinFour_offerRevenue_lt hN⟩

/-- Every mechanism `(p, x)` satisfying `IsBayesianAdmissible jinFourLaws p x` earns expected
total payment at most `jinFourSPM`. -/
theorem jinFour_optimalRevenue_le {p x : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hM : IsBayesianAdmissible jinFourLaws p x) :
    ∫ t, ∑ j, x t j ∂Measure.pi jinFourLaws ≤ jinFourSPM :=
  jinFour_isLUB_optimalRevenue.1 ⟨p, x, hM, rfl⟩

/-- The sequential posted-price benchmark `sequentialPostedPriceBenchmark jinFourLaws` equals
`ENNReal.ofReal jinFourSPM`. -/
theorem jinFour_sequentialPostedPriceBenchmark_eq :
    sequentialPostedPriceBenchmark jinFourLaws = ENNReal.ofReal jinFourSPM := by
  rw [jinFourLaws_eq_cons, sequentialPostedPriceBenchmark_equalRevenue_cons
    isEqualRevenueLaw_triangularInfLaw jinFourTail jinFourTail_isFiniteTriangularLawWith
    jinFourTops_antitone, one_add_jinFourTail_revenue]

/-- **OPT versus AR bounds in the four-buyer instance.** Every mechanism `(p, x)` satisfying
`IsBayesianAdmissible jinFourLaws p x` has `ENNReal.ofReal` of its expected payment at most
`ENNReal.ofReal (21597 / 10000) * anonymousReserveBenchmark jinFourLaws`, and there exists an
`IsBayesianAdmissible jinFourLaws` mechanism whose `ENNReal.ofReal` expected payment strictly
exceeds `ENNReal.ofReal (431 / 200) * anonymousReserveBenchmark jinFourLaws`. -/
theorem jinFour_optimal_ratio_mem :
    (∀ p x, IsBayesianAdmissible jinFourLaws p x →
      ENNReal.ofReal (∫ t, ∑ j, x t j ∂Measure.pi jinFourLaws) ≤
        ENNReal.ofReal (21597 / 10000) * anonymousReserveBenchmark jinFourLaws) ∧
      ∃ p x, IsBayesianAdmissible jinFourLaws p x ∧
        ENNReal.ofReal (431 / 200) * anonymousReserveBenchmark jinFourLaws <
          ENNReal.ofReal (∫ t, ∑ j, x t j ∂Measure.pi jinFourLaws) := by
  have hAR := jinFour_reserveBenchmark_mem
  have hS := jinFourSPM_mem
  constructor
  · intro p x hM
    refine le_trans (ENNReal.ofReal_le_ofReal (jinFour_optimalRevenue_le hM)) ?_
    refine le_trans ?_ (mul_le_mul' le_rfl hAR.1)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hS.2])
  · -- Offers at a large finite price exceed `2.155 · 1.002`.
    obtain ⟨_, ⟨p, x, hM, hR⟩, hlt⟩ :=
      jinFour_isLUB_optimalRevenue.exists_between (b := 431 / 200 * (501 / 500))
        (by linarith [hS.1])
    refine ⟨p, x, hM, ?_⟩
    rw [hR]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hAR.2) ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr hlt.1

/-! ## The three-buyer instance -/

/-- In the three-buyer instance, the finite buyers’ value laws, in order, are the triangular law
with parameters `jinThreeθ₁` and the point mass at `jinThreeV₂`. -/
noncomputable def jinThreeTail : Fin 2 → Measure ℝ := ![triLaw jinThreeθ₁, Measure.dirac jinThreeV₂]

/-- The finite buyers’ top values in the three-buyer instance, in index order, are
`(15699/10000, jinThreeV₂)`. -/
noncomputable def jinThreeTops : Fin 2 → ℝ := ![15699 / 10000, jinThreeV₂]

/-- In the three-buyer instance the finite buyers’ top-atom probabilities, in index order, are
`(r₁/(v₁+r₁), 1)`, where `v₁` and `r₁` are the top and scale in `jinThreeθ₁`. -/
noncomputable def jinThreeTopQuantiles : Fin 2 → ℝ :=
  ![jinThreeθ₁.r / (jinThreeθ₁.v + jinThreeθ₁.r), 1]

instance (i : Fin 2) : IsProbabilityMeasure (jinThreeTail i) := by
  fin_cases i
  · change IsProbabilityMeasure (triLaw jinThreeθ₁); infer_instance
  · change IsProbabilityMeasure (Measure.dirac jinThreeV₂); infer_instance

/-- The three-buyer law vector `jinThreeLaws` is `Fin.cons triangularInfLaw jinThreeTail`. -/
theorem jinThreeLaws_eq_cons : jinThreeLaws = Fin.cons triangularInfLaw jinThreeTail := rfl

/-- Each finite buyer `jinThreeTail i` (`i : Fin 2`) satisfies `IsFiniteTriangularLawWith` with
top `jinThreeTops i` and top quantile `jinThreeTopQuantiles i`. -/
theorem jinThreeTail_isFiniteTriangularLawWith (i : Fin 2) :
    IsFiniteTriangularLawWith (jinThreeTail i) (jinThreeTops i) (jinThreeTopQuantiles i) := by
  fin_cases i
  · exact IsFiniteTriangularLawWith.tri jinThreeθ₁
  · exact IsFiniteTriangularLawWith.dirac (by linarith [jinThreeV₂_mem.1])

/-- The two finite buyer tops `jinThreeTops` of the three-buyer instance are in nonincreasing
order (`Antitone (jinThreeTops ∘ 1)`). -/
theorem jinThreeTops_antitone : Antitone (jinThreeTops ∘ (1 : Equiv.Perm (Fin 2))) := by
  have h := jinThreeV₂_mem
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [jinThreeTops]
  linarith [h.2]

/-- The supremum closed form for the three-buyer instance satisfies `1 +
sequentialPostedPriceRevenue jinThreeTail 1 jinThreeTops = jinThreeSPM`. -/
theorem one_add_jinThreeTail_revenue :
    1 + sequentialPostedPriceRevenue jinThreeTail 1 jinThreeTops = jinThreeSPM := by
  have h1 := sequentialPostedPriceRevenue_equalRevenue_cons isEqualRevenueLaw_triangularInfLaw
    jinThreeTail 1 jinThreeTops zero_le_one
  rw [consOrder_one] at h1
  have h2 := jinThree_offerRevenue (N := 1) zero_le_one
  rw [show jinThreeOffers 1 = Fin.cons 1 jinThreeTops from rfl, jinThreeLaws_eq_cons, h1] at h2
  linarith

/-- **Optimal revenue in the three-buyer instance.** Over all mechanisms `(p, x)` satisfying
`IsBayesianAdmissible jinThreeLaws p x`, the least upper bound of expected total payments `∫ t,
∑ j, x t j ∂Measure.pi jinThreeLaws` is `jinThreeSPM`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM J. Comput.* 49(5) (2020), 927–958 (doi:10.1137/19M126178X); arXiv:1804.00480v2, §5, Lemma
1 and Theorem 3. -/
theorem jinThree_isLUB_optimalRevenue :
    IsLUB {R | ∃ p x, IsBayesianAdmissible jinThreeLaws p x ∧
        ∫ t, ∑ j, x t j ∂Measure.pi jinThreeLaws = R} jinThreeSPM := by
  have h := isLUB_equalRevenue_cons_optimalRevenue isEqualRevenueLaw_triangularInfLaw jinThreeTail
    jinThreeTail_isFiniteTriangularLawWith jinThreeTops_antitone
  rw [one_add_jinThreeTail_revenue] at h
  exact h

/-- For any `N ≥ 0`, the sequential posted-price mechanism `sequentialPostedPrice 1
(jinThreeOffers N)` satisfies `IsBayesianAdmissible jinThreeLaws`. -/
theorem jinThree_offers_isBayesianAdmissible {N : ℝ} (hN : 0 ≤ N) :
    IsBayesianAdmissible jinThreeLaws (sequentialPostedPrice 1 (jinThreeOffers N)).alloc
      (sequentialPostedPrice 1 (jinThreeOffers N)).pay := by
  have h := jinThreeV₂_mem
  refine sequentialPostedPrice_isBayesianAdmissible jinThreeLaws (fun i => ?_) 1 fun i => ?_
  · fin_cases i
    · exact isEqualRevenueLaw_triangularInfLaw.measure_Iio_zero
    · exact (jinThreeTail_isFiniteTriangularLawWith 0).measure_Iio_zero
    · exact (jinThreeTail_isFiniteTriangularLawWith 1).measure_Iio_zero
  · fin_cases i <;> simp [jinThreeOffers, hN]
    · norm_num
    · linarith [h.1]

/-- For any `N ≥ 0`, the expected payment `N / (N + 1) * jinThreeSPM` belongs to the set of
`IsBayesianAdmissible jinThreeLaws` expected revenues and is strictly less than `jinThreeSPM`. -/
theorem jinThree_offers_mem_optimalRevenue {N : ℝ} (hN : 0 ≤ N) :
    N / (N + 1) * jinThreeSPM ∈ {R | ∃ p x, IsBayesianAdmissible jinThreeLaws p x ∧
        ∫ t, ∑ j, x t j ∂Measure.pi jinThreeLaws = R} ∧
      N / (N + 1) * jinThreeSPM < jinThreeSPM :=
  ⟨⟨_, _, jinThree_offers_isBayesianAdmissible hN, jinThree_offerRevenue hN⟩,
    (jinThree_offerRevenue hN).symm ▸ jinThree_offerRevenue_lt hN⟩

/-- Every mechanism `(p, x)` satisfying `IsBayesianAdmissible jinThreeLaws p x` earns expected
total payment at most `jinThreeSPM`. -/
theorem jinThree_optimalRevenue_le {p x : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hM : IsBayesianAdmissible jinThreeLaws p x) :
    ∫ t, ∑ j, x t j ∂Measure.pi jinThreeLaws ≤ jinThreeSPM :=
  jinThree_isLUB_optimalRevenue.1 ⟨p, x, hM, rfl⟩

/-- The sequential posted-price benchmark `sequentialPostedPriceBenchmark jinThreeLaws` equals
`ENNReal.ofReal jinThreeSPM`. -/
theorem jinThree_sequentialPostedPriceBenchmark_eq :
    sequentialPostedPriceBenchmark jinThreeLaws = ENNReal.ofReal jinThreeSPM := by
  rw [jinThreeLaws_eq_cons, sequentialPostedPriceBenchmark_equalRevenue_cons
    isEqualRevenueLaw_triangularInfLaw jinThreeTail jinThreeTail_isFiniteTriangularLawWith
    jinThreeTops_antitone, one_add_jinThreeTail_revenue]

/-- **OPT versus AR bounds in the three-buyer instance.** Every mechanism `(p, x)` satisfying
`IsBayesianAdmissible jinThreeLaws p x` has `ENNReal.ofReal` of its expected payment at most
`ENNReal.ofReal (213615 / 100000) * anonymousReserveBenchmark jinThreeLaws`, and there exists an
`IsBayesianAdmissible jinThreeLaws` mechanism whose `ENNReal.ofReal` expected payment strictly
exceeds `ENNReal.ofReal (533 / 250) * anonymousReserveBenchmark jinThreeLaws`. -/
theorem jinThree_optimal_ratio_mem :
    (∀ p x, IsBayesianAdmissible jinThreeLaws p x →
      ENNReal.ofReal (∫ t, ∑ j, x t j ∂Measure.pi jinThreeLaws) ≤
        ENNReal.ofReal (213615 / 100000) * anonymousReserveBenchmark jinThreeLaws) ∧
      ∃ p x, IsBayesianAdmissible jinThreeLaws p x ∧
        ENNReal.ofReal (533 / 250) * anonymousReserveBenchmark jinThreeLaws <
          ENNReal.ofReal (∫ t, ∑ j, x t j ∂Measure.pi jinThreeLaws) := by
  have hAR := jinThree_reserveBenchmark_mem
  have hS := jinThreeSPM_mem
  constructor
  · intro p x hM
    refine le_trans (ENNReal.ofReal_le_ofReal (jinThree_optimalRevenue_le hM)) ?_
    refine le_trans ?_ (mul_le_mul' le_rfl hAR.1)
    rw [← ENNReal.ofReal_mul (by norm_num), mul_one]
    exact ENNReal.ofReal_le_ofReal hS.2.le
  · obtain ⟨_, ⟨p, x, hM, hR⟩, hlt⟩ :=
      jinThree_isLUB_optimalRevenue.exists_between (b := 533 / 250 * (5009 / 5000))
        (by linarith [hS.1])
    refine ⟨p, x, hM, ?_⟩
    rw [hR]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hAR.2) ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr hlt.1

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
