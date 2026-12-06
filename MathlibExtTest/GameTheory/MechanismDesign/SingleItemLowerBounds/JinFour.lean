/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFour

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFour

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- Atoms: the finite triangular laws carry the published monopoly quantiles at their tops.
example : acceptProb (triLaw jinFourθ₁) (1157 / 625) = 1459 / 5000 := jinFour_top_atoms.1

example : acceptProb (triLaw jinFourθ₂) (97 / 100) = 3069 / 5000 := jinFour_top_atoms.2

-- Support: nothing above the top `1.8512`.
example : acceptProb (triLaw jinFourθ₁) 2 = 0 := by
  rw [acceptProb_triLaw]; norm_num [jinFourθ₁]

-- The published strict `2.15`, in the extended benchmarks.
example : ENNReal.ofReal (215 / 100) * anonymousReserveBenchmark jinFourLaws <
    sequentialPostedPriceBenchmark jinFourLaws := by
  refine lt_of_le_of_lt ?_ jinFour_benchmark_gap.2.1
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by norm_num)) le_rfl

-- `jinFourSPM` rounds to the published `2.1596`, but is not that decimal; it is not identified
-- with the optimum here. The candidate reserve `v₁` rounds to `1.0000`.
example : |jinFourSPM - 21596 / 10000| < 5 / 100000 := by
  have h := jinFourSPM_mem; rw [abs_lt]; constructor <;> linarith [h.1, h.2]

example : jinFourSPM ≠ 21596 / 10000 := by norm_num [jinFourSPM]

-- `jinFourSPM` is the source's expression `1 + Σ_{i=1}^{3} vᵢ qᵢ ∏_{j=1}^{i-1} (1 - qⱼ)` at the
-- published tops and quantiles.
example : jinFourSPM = 1 + 1157 / 625 * (1459 / 5000) +
    97 / 100 * (3069 / 5000) * (1 - 1459 / 5000) +
      7231 / 10000 * 1 * (1 - 1459 / 5000) * (1 - 3069 / 5000) := by
  norm_num [jinFourSPM]

example : |∫ b, reserveReceipt (1157 / 625) b ∂Measure.pi jinFourLaws - 1| < 5 / 100000 := by
  rw [jinFour_reserveRevenue_v₁, abs_lt]; constructor <;> norm_num

-- The offer vector with first price `N` earns `N / (N + 1)` of `jinFourSPM`: with `N = 1` the whole
-- sequence earns half the value, and with `N = 3` it earns the exact rational
-- `3 / 4 · jinFourSPM` (the revenue of all four offers, not of the first offer alone).
example : sequentialPostedPriceRevenue jinFourLaws 1 (jinFourOffers 1) = jinFourSPM / 2 := by
  rw [jinFour_offerRevenue (by norm_num)]; ring

example : sequentialPostedPriceRevenue jinFourLaws 1 (jinFourOffers 3) =
    1619703990903 / 1000000000000 := by
  rw [jinFour_offerRevenue (by norm_num)]; norm_num [jinFourSPM]

-- Actual reserve revenue against the benchmark: the reserve `v₁` earns
-- `5568713891 / 5568750000`, which is at most the anonymous reserve benchmark (a weak
-- inequality; the landed lower bound needs `0 ≤ r` but no almost sure hypothesis), and the
-- benchmark is not at most `0.99`.
example : ENNReal.ofReal (5568713891 / 5568750000) ≤ anonymousReserveBenchmark jinFourLaws := by
  rw [← jinFour_reserveRevenue_v₁]
  exact ofReal_integral_reserveReceipt_le_benchmark _ (by norm_num)

example : ¬ anonymousReserveBenchmark jinFourLaws ≤ ENNReal.ofReal (99 / 100) := by
  intro h
  have h1 := (ofReal_integral_reserveReceipt_le_benchmark jinFourLaws
    (by norm_num : (0 : ℝ) ≤ 1157 / 625)).trans h
  rw [jinFour_reserveRevenue_v₁, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
  norm_num at h1

-- Above every finite top the second-highest value almost surely does not exceed the reserve,
-- yet the reserve `2` still earns `2 / 3`, from the unbounded `TRI(∞)` buyer alone.
example : ∫ b, reserveReceipt 2 b ∂Measure.pi jinFourLaws = 2 / 3 := by
  rw [integral_reserveReceipt_of_secondHighestBid_le jinFourLaws jinFour_price_le
    (by norm_num) (by norm_num), Fin.prod_univ_four]
  change 2 * (1 - triangularInfLaw.real (Iio 2) * (triLaw jinFourθ₁).real (Iio 2) *
    (triLaw jinFourθ₂).real (Iio 2) * (Measure.dirac (7231 / 10000 : ℝ)).real (Iio 2)) = 2 / 3
  rw [triangularInfLaw_real_Iio (by norm_num), triLaw_real_Iio_eq _ (by norm_num),
    triLaw_real_Iio_eq _ (by norm_num)]
  norm_num [jinFourθ₁, jinFourθ₂, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]

-- The certificate is not vacuous: it fails at the bound `1`.
example : gridCheck 240 445 1 (fun m => jinFourCdfQ false ((m : ℚ) / 240))
    (fun m => jinFourCdfQ true ((m : ℚ) / 240)) = false := by decide +kernel

-- Endpoints: with first price `N = 0` the first buyer takes the item at price `0`, so the whole
-- sequence earns `0`, still below `jinFourSPM`.
example : sequentialPostedPriceRevenue jinFourLaws 1 (jinFourOffers 0) = 0 := by
  rw [jinFour_offerRevenue le_rfl]; simp

example : sequentialPostedPriceRevenue jinFourLaws 1 (jinFourOffers 0) < jinFourSPM :=
  jinFour_offerRevenue_lt le_rfl

-- The reserve bound at both ends of the certificate's range `[0, 445 / 240]` and above it.
example : ∫ b, reserveReceipt 0 b ∂Measure.pi jinFourLaws ≤ 501 / 500 :=
  jinFour_reserveRevenue_le le_rfl

example : ∫ b, reserveReceipt (445 / 240) b ∂Measure.pi jinFourLaws ≤ 501 / 500 :=
  jinFour_reserveRevenue_le (by norm_num)

example : ∫ b, reserveReceipt (446 / 240) b ∂Measure.pi jinFourLaws ≤ 501 / 500 :=
  jinFour_reserveRevenue_le (by norm_num)

-- No member of the exhibited family reaches `jinFourSPM` (here `N = 10⁶`); this is about the
-- family `(N, v₁, v₂, v₃)` only, not about the sequential posted-price benchmark.
example : sequentialPostedPriceRevenue jinFourLaws 1 (jinFourOffers 1000000) < jinFourSPM :=
  jinFour_offerRevenue_lt (by norm_num)

-- The rational distribution functions against the actual laws. At nonnegative rational points
-- they are the closed and strict distribution functions (`jinFour_real_cdf`). For the limiting
-- buyer `TRI(∞)` both are `1/2` at `t = 1`, as its own law gives; at buyer `1`'s top `1.8512` the
-- closed value is `1` and the strict one `1 - 0.2918`, so they differ at the atom.
example : (jinFourLaws 0).real (Iic ((1 : ℚ) : ℝ)) = (jinFourCdfQ false 1 0 : ℝ) ∧
    (jinFourLaws 0).real (Iio ((1 : ℚ) : ℝ)) = (jinFourCdfQ true 1 0 : ℝ) ∧
    triangularInfLaw.real (Iic (1 : ℝ)) = 1 / 2 ∧ jinFourCdfQ false 1 0 = 1 / 2 ∧
    jinFourCdfQ true 1 0 = 1 / 2 := by
  refine ⟨jinFour_real_cdf false zero_le_one 0, jinFour_real_cdf true zero_le_one 0, ?_,
    by norm_num [jinFourCdfQ], by norm_num [jinFourCdfQ]⟩
  rw [triangularInfLaw_real_Iic zero_le_one]; norm_num

example : (jinFourLaws 1).real (Iic ((1157 / 625 : ℚ) : ℝ)) = 1 ∧
    (jinFourLaws 1).real (Iio ((1157 / 625 : ℚ) : ℝ)) = 3541 / 5000 := by
  have hc : (jinFourLaws 1).real (Iic ((1157 / 625 : ℚ) : ℝ)) =
      (jinFourCdfQ false (1157 / 625) 1 : ℝ) := jinFour_real_cdf false (by norm_num) 1
  have hs : (jinFourLaws 1).real (Iio ((1157 / 625 : ℚ) : ℝ)) =
      (jinFourCdfQ true (1157 / 625) 1 : ℝ) := jinFour_real_cdf true (by norm_num) 1
  rw [hc, hs]
  constructor <;> norm_num [jinFourCdfQ]

-- A wrong value: at the atom the strict entry is not `1`, which a closed table would give.
example : jinFourCdfQ true (1157 / 625) 1 ≠ 1 := by norm_num [jinFourCdfQ]

-- Outside `t ≥ 0` the table need not agree with the laws: at `t = -1/2` buyer `0`'s closed and
-- strict entries are `-1`, while both actual probabilities are `0`.
example : jinFourCdfQ false (-1 / 2) 0 = -1 ∧ jinFourCdfQ true (-1 / 2) 0 = -1 ∧
    (jinFourLaws 0).real (Iic (-1 / 2 : ℝ)) = 0 ∧ (jinFourLaws 0).real (Iio (-1 / 2 : ℝ)) = 0 := by
  refine ⟨by norm_num [jinFourCdfQ], by norm_num [jinFourCdfQ], ?_, ?_⟩
  · change triangularInfLaw.real (Iic (-1 / 2 : ℝ)) = 0
    exact triangularInfLaw_real_Iic_of_neg (by norm_num)
  · change triangularInfLaw.real (Iio (-1 / 2 : ℝ)) = 0
    exact triangularInfLaw_real_Iio_of_nonpos (by norm_num)

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_reserveRevenue_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinFour_reserveRevenue_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_benchmark_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinFour_benchmark_gap

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.ofReal_jinFourSPM_le_benchmark' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ofReal_jinFourSPM_le_benchmark

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFour
