/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.GridCertificate
public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeRoot
public import MathlibExt.GameTheory.MechanismDesign.SingleSamplePricing

@[expose] public section

/-! # Jin et al.'s three buyers: sequential pricing beats 2.13 times anonymous reserves

In §5, proof of Theorem 3, Jin, Lu, Tang and Xiao choose a limiting buyer `TRI(∞)`,
a finite buyer `TRI(v₁, 1 / v₁²)` and a deterministic value `v₂` satisfying their reserve
equation. Figure 4 reports `v₁ ≈ 1.5699`, `v₂ ≈ 0.8399` and `OPT ≈ 2.1361`. Here we fix the
exact rational `v₁ = 15699/10000` and use `jinThreeV₂`, a chosen root in `(0.83985, 0.83995)`,
not the printed decimal for `v₂`. No uniqueness of that root is needed.

* The candidate reserve `v₁` earns exactly `1` (`jinThree_reserveRevenue_v₁`), and every
  reserve `r ≥ 0` earns at most `1.0018` (`jinThree_reserveRevenue_le`, by the kernel-checked
  certificate `gridCheck` on the grid `m / 240`; no grid point lies in the bracket of `v₂`). So
  the anonymous reserve benchmark lies in `[1, 1.0018]` (`jinThree_reserveBenchmark_mem`).
* In index order the three offers `N, v₁, v₂`, for `N ≥ 0`, earn exactly
  `N / (N + 1) · jinThreeSPM` (`jinThree_offerRevenue`). Each such offer vector earns strictly
  less than `jinThreeSPM` (`jinThree_offerRevenue_lt`), while the sequential posted-price
  benchmark is at least `ENNReal.ofReal jinThreeSPM` (`ofReal_jinThreeSPM_le_benchmark`).
  This does not settle attainment by any other offers, visit order or mechanism.
  `jinThreeSPM_mem` puts the constant in `(2.13605, 2.13615)`.
* `jinThree_benchmark_gap`: `2.132` times the anonymous reserve benchmark is strictly below the
  sequential posted-price benchmark.

The paper's proof of Theorem 3 uses Lemma 1 for `OPT = 1 + 1/v₁ + v₂(1 - 1/v₁²)` and
Lemma 9 for `AR = 1`. Those are source claims, not conclusions of this module: we do not
compute optimal-auction revenue or prove which reserve is best. The benchmark inequality here
compares sequential posted pricing with anonymous reserves.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X; §5, proof of Theorem 3 of the author
version, arXiv:1804.00480v2 (2020).
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ## The laws -/

/-- The second buyer's finite triangular parameters: top `v₁ = 15699/10000` and scale
`r₁ = 156990000/146458601 = v₁ q₁/(1-q₁)`, with top-atom mass `q₁ = 1/v₁² ∈ (0,1)`. -/
noncomputable def jinThreeθ₁ : TriParam :=
  ⟨15699 / 10000, 156990000 / 146458601, by norm_num, by norm_num⟩

/-- The three marginal value laws, in order: the limiting triangular buyer with CDF `x/(1+x)`
for `x ≥ 0` and zero below zero, the finite triangular law with top `v₁ = 15699/10000` and
top-atom mass `1/v₁²`, and the point mass at the chosen root `v₂ = jinThreeV₂`. -/
noncomputable def jinThreeLaws : Fin 3 → Measure ℝ :=
  ![triangularInfLaw, triLaw jinThreeθ₁, Measure.dirac jinThreeV₂]

instance instIsProbabilityMeasureRealJinThreeLaws (i : Fin 3) :
    IsProbabilityMeasure (jinThreeLaws i) := by
  fin_cases i
  · change IsProbabilityMeasure triangularInfLaw; infer_instance
  · change IsProbabilityMeasure (triLaw jinThreeθ₁); infer_instance
  · change IsProbabilityMeasure (Measure.dirac jinThreeV₂); infer_instance

/-- At the positive top price `v₁ = 15699/10000`, the second buyer accepts with probability
`1/v₁²`: a value equal to the posted price buys. -/
theorem jinThree_top_atom :
    acceptProb (triLaw jinThreeθ₁) (15699 / 10000) = 1 / (15699 / 10000) ^ 2 := by
  rw [acceptProb_triLaw]
  norm_num [jinThreeθ₁]

theorem isRegular_jinThreeLaws (i : Fin 3) : IsRegular (jinThreeLaws i) := by
  fin_cases i
  · exact isRegular_triangularInfLaw
  · exact isRegular_triLaw _
  · exact isRegular_dirac _

/-- Under the product of the three value laws `jinThreeLaws`, the second-highest bid is at most
`v₁ = 15699/10000` almost surely. The limiting triangular buyer need not be bounded by `v₁`. -/
theorem jinThree_price_le :
    ∀ᵐ b ∂Measure.pi jinThreeLaws, secondHighestBid b ≤ 15699 / 10000 := by
  have h := ae_forall_mem_of_ae jinThreeLaws (s := ![univ, Iic (15699 / 10000),
    Iic (16799 / 20000)]) (by
      intro i
      fin_cases i
      · exact Eventually.of_forall fun _ => mem_univ _
      · exact ae_triLaw_le jinThreeθ₁
      · exact (ae_dirac_iff measurableSet_Iic).mpr jinThreeV₂_mem.2.le)
  filter_upwards [h] with b hb
  refine secondHighestBid_le_of_forall_ne (by norm_num) 0 fun j hj => ?_
  have := hb j
  fin_cases j
  · exact absurd rfl hj
  · exact this
  · exact le_trans (show _ ≤ (16799 / 20000 : ℝ) from this) (by norm_num)

/-! ## The reserve certificate -/

/-- A rational table for the three marginal CDFs at `t`. Its probability interpretation is for
`t ≥ 0` outside `(16797/20000, 16799/20000)`, the bracket for the chosen root: `strict = true`
uses `Pr[V < t]`, while `strict = false` uses `Pr[V ≤ t]`. The first entry is `t/(t+1)`;
this formula does not give the CDF below zero. -/
def jinThreeCdfQ (strict : Bool) (t : ℚ) : Fin 3 → ℚ :=
  ![t / (t + 1),
    if (if strict then 15699 / 10000 < t else 15699 / 10000 ≤ t) then 1
      else t / (t + 156990000 / 146458601),
    if 16799 / 20000 ≤ t then 1 else 0]

theorem jinThree_root_real (strict : Bool) {t : ℚ}
    (hout : t ≤ 16797 / 20000 ∨ 16799 / 20000 ≤ t) :
    (Measure.dirac jinThreeV₂).real (if strict then Iio (t : ℝ) else Iic (t : ℝ)) =
      ((if 16799 / 20000 ≤ t then 1 else 0 : ℚ) : ℝ) := by
  have hm := jinThreeV₂_mem
  rcases hout with h | h
  · have h' : (t : ℝ) ≤ 16797 / 20000 := by
      have := (Rat.cast_le (K := ℝ)).mpr h; push_cast at this; exact this
    have hn : ¬ (16799 / 20000 : ℚ) ≤ t := by intro h2; linarith
    rw [ite_eq_right hn, Rat.cast_zero]
    cases strict
    · simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
        show ¬ jinThreeV₂ ≤ (t : ℝ) by linarith [hm.1]]
    · simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio,
        show ¬ jinThreeV₂ < (t : ℝ) by linarith [hm.1]]
  · have h' : (16799 / 20000 : ℝ) ≤ t := by
      have := (Rat.cast_le (K := ℝ)).mpr h; push_cast at this; exact this
    rw [ite_eq_left h, Rat.cast_one]
    cases strict
    · simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
        show jinThreeV₂ ≤ (t : ℝ) by linarith [hm.2]]
    · simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio,
        show jinThreeV₂ < (t : ℝ) by linarith [hm.2]]

theorem jinThree_real_cdf (strict : Bool) {t : ℚ} (ht : 0 ≤ t)
    (hout : t ≤ 16797 / 20000 ∨ 16799 / 20000 ≤ t) (i : Fin 3) :
    (jinThreeLaws i).real (if strict then Iio (t : ℝ) else Iic (t : ℝ)) =
      (jinThreeCdfQ strict t i : ℝ) := by
  fin_cases i
  · cases strict
    · exact triangularInfLaw_real_Iic_cast ht
    · exact triangularInfLaw_real_Iio_cast ht
  · cases strict
    · exact triLaw_real_Iic_cast jinThreeθ₁ (by norm_num [jinThreeθ₁])
        (by norm_num [jinThreeθ₁]) ht
    · exact triLaw_real_Iio_cast jinThreeθ₁ (by norm_num [jinThreeθ₁])
        (by norm_num [jinThreeθ₁]) ht
  · exact jinThree_root_real strict hout

/-- For every integer `m` from 0 through 376, the grid point `m/240` is either at most
`16797/20000` or at least `16799/20000`, so it avoids the open bracket for `jinThreeV₂`. -/
theorem jinThree_grid_avoids :
    (List.range 377).all (fun m => decide ((m : ℚ) / 240 ≤ 16797 / 20000 ∨
      16799 / 20000 ≤ (m : ℚ) / 240)) = true := by
  decide +kernel

theorem jinThree_grid_out {m : ℕ} (hm : m < 377) :
    (m : ℚ) / 240 ≤ 16797 / 20000 ∨ 16799 / 20000 ≤ (m : ℚ) / 240 := by
  have := List.all_eq_true.mp jinThree_grid_avoids m (List.mem_range.mpr hm)
  simpa using this

/-- **A passing reserve certificate.** On the 377-cell grid of width `1/240`, the rational
check at bound `5009/5000` returns true for the closed and strict CDF tables of `jinThreeLaws`. -/
theorem jinThree_gridCheck :
    gridCheck 240 377 (5009 / 5000) (fun m => jinThreeCdfQ false ((m : ℚ) / 240))
      (fun m => jinThreeCdfQ true ((m : ℚ) / 240)) = true := by
  decide +kernel

/-- **An upper bound for every nonnegative reserve.** Under the independent product of the
three laws `jinThreeLaws`, the expected receipt at any reserve `r ≥ 0` is at most `5009/5000`.
This does not identify a reserve that maximizes the receipt. -/
theorem jinThree_reserveRevenue_le {r : ℝ} (hr0 : 0 ≤ r) :
    ∫ b, reserveReceipt r b ∂Measure.pi jinThreeLaws ≤ 5009 / 5000 := by
  have hcast : ∀ m : ℕ, (m : ℝ) / 240 = (((m : ℚ) / 240 : ℚ) : ℝ) := fun m => by push_cast; rfl
  by_cases hr : r ≤ ((377 : ℕ) : ℝ) / (240 : ℕ)
  · have := reserveRevenue_le_of_gridCheck jinThreeLaws (by norm_num) (by norm_num)
      (A := 5009 / 5000) (g := fun m => jinThreeCdfQ false ((m : ℚ) / 240))
      (l := fun m => jinThreeCdfQ true ((m : ℚ) / 240))
      (fun m hm i => by
        push_cast
        rw [hcast]; exact jinThree_real_cdf false (by positivity) (jinThree_grid_out hm) i)
      (fun k hk i => by
        push_cast
        rw [hcast]; exact jinThree_real_cdf true (by positivity) (jinThree_grid_out hk) i)
      (jinThree_price_le.mono fun b hb => hb.trans (by norm_num)) jinThree_gridCheck hr0 hr
    rwa [show ((5009 / 5000 : ℚ) : ℝ) = 5009 / 5000 by norm_num] at this
  · push_cast at hr
    rw [not_le] at hr
    rw [integral_reserveReceipt_of_secondHighestBid_le jinThreeLaws jinThree_price_le
      (by linarith) (by linarith), Fin.prod_univ_three]
    change r * (1 - triangularInfLaw.real (Iio r) * (triLaw jinThreeθ₁).real (Iio r) *
      (Measure.dirac jinThreeV₂).real (Iio r)) ≤ _
    rw [triangularInfLaw_real_Iio hr0, triLaw_real_Iio_eq _ hr0,
      ite_eq_left (by simp only [jinThreeθ₁]; linarith)]
    have hd : (Measure.dirac jinThreeV₂).real (Iio r) = 1 := by
      simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio,
        show jinThreeV₂ < r by linarith [jinThreeV₂_mem.2]]
    rw [hd]
    have h1 : r * (1 - r / (r + 1) * 1 * 1) = r / (r + 1) := by field_simp; ring
    rw [h1, div_le_iff₀ (by linarith)]
    nlinarith

/-- **The reserve at the second buyer's top earns one.** Under the product of `jinThreeLaws`,
the expected reserve-auction receipt at `v₁ = 15699/10000` is exactly `1`. This is a calculation
at one reserve, not a proof of optimality. -/
theorem jinThree_reserveRevenue_v₁ :
    ∫ b, reserveReceipt (15699 / 10000) b ∂Measure.pi jinThreeLaws = 1 := by
  rw [integral_reserveReceipt_of_secondHighestBid_le jinThreeLaws jinThree_price_le
    (by norm_num) le_rfl, Fin.prod_univ_three]
  change (15699 / 10000 : ℝ) * (1 - triangularInfLaw.real (Iio (15699 / 10000)) *
    (triLaw jinThreeθ₁).real (Iio (15699 / 10000)) *
    (Measure.dirac jinThreeV₂).real (Iio (15699 / 10000))) = _
  rw [triangularInfLaw_real_Iio (by norm_num), triLaw_real_Iio_eq _ (by norm_num)]
  have hd : (Measure.dirac jinThreeV₂).real (Iio (15699 / 10000)) = 1 := by
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio,
      show jinThreeV₂ < 15699 / 10000 by linarith [jinThreeV₂_mem.2]]
  rw [hd]
  norm_num [jinThreeθ₁]

theorem jinThree_reserveBenchmark_mem :
    ENNReal.ofReal 1 ≤ anonymousReserveBenchmark jinThreeLaws ∧
      anonymousReserveBenchmark jinThreeLaws ≤ ENNReal.ofReal (5009 / 5000) := by
  constructor
  · rw [← jinThree_reserveRevenue_v₁]
    exact ofReal_integral_reserveReceipt_le_benchmark jinThreeLaws (by norm_num)
  · exact anonymousReserveBenchmark_le_ofReal jinThreeLaws jinThree_price_le
      fun r hr => jinThree_reserveRevenue_le hr

/-! ## The revenue of the fixed-order offers -/

/-- The constant `1 + 1/v₁ + v₂(1 - 1/v₁²)` with `v₁ = 15699/10000` and the chosen
root `v₂ = jinThreeV₂`. This is the expression used in the proof of Theorem 3 of Jin, Lu,
Tang and Xiao (arXiv:1804.00480v2, §5); this definition does not assert auction optimality. -/
noncomputable def jinThreeSPM : ℝ :=
  1 + 1 / (15699 / 10000) + jinThreeV₂ * (1 - 1 / (15699 / 10000) ^ 2)

theorem jinThreeSPM_mem : jinThreeSPM ∈ Ioo (213605 / 100000) (213615 / 100000) := by
  have hm := jinThreeV₂_mem
  constructor <;> (unfold jinThreeSPM; norm_num; linarith [hm.1, hm.2])

/-- The price vector `(N, 15699/10000, jinThreeV₂)` for the three buyers in index order. -/
noncomputable def jinThreeOffers (N : ℝ) : Fin 3 → ℝ := ![N, 15699 / 10000, jinThreeV₂]

/-- **Expected receipt of all three offers.** For a first price `N ≥ 0`, visiting the three
independent buyers `jinThreeLaws` in index order with the prices `N, 15699/10000, jinThreeV₂`
earns exactly `N / (N + 1) * jinThreeSPM`. This is the receipt of the entire sequence. -/
theorem jinThree_offerRevenue {N : ℝ} (hN : 0 ≤ N) :
    sequentialPostedPriceRevenue jinThreeLaws 1 (jinThreeOffers N) =
      N / (N + 1) * jinThreeSPM := by
  rw [sequentialPostedPriceRevenue_one_eq]
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, jinThreeOffers, Fin.isValue,
    Matrix.cons_val, Fin.reduceLT, ite_true, ite_false, mul_one, ← compl_Iio,
    probReal_compl_eq_one_sub measurableSet_Iio]
  change N * (1 - triangularInfLaw.real (Iio N)) +
      15699 / 10000 * ((1 - (triLaw jinThreeθ₁).real (Iio (15699 / 10000))) *
        triangularInfLaw.real (Iio N)) +
      jinThreeV₂ * ((1 - (Measure.dirac jinThreeV₂).real (Iio jinThreeV₂)) *
        (triangularInfLaw.real (Iio N) * (triLaw jinThreeθ₁).real (Iio (15699 / 10000)))) = _
  rw [triangularInfLaw_real_Iio hN, triLaw_real_Iio_eq _ (by norm_num)]
  have hd : (Measure.dirac jinThreeV₂).real (Iio jinThreeV₂) = 0 := by
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
  rw [hd]
  simp only [jinThreeθ₁, jinThreeSPM, lt_self_iff_false, ite_false]
  field_simp
  ring

/-- **Strict bound for this offer family.** For each first price `N ≥ 0`, the expected
receipt of `jinThreeOffers N` offered in index order to `jinThreeLaws` is strictly below
`jinThreeSPM`. This does not compare other price vectors or visit orders with `jinThreeSPM`. -/
theorem jinThree_offerRevenue_lt {N : ℝ} (hN : 0 ≤ N) :
    sequentialPostedPriceRevenue jinThreeLaws 1 (jinThreeOffers N) < jinThreeSPM := by
  rw [jinThree_offerRevenue hN]
  have hS : 0 < jinThreeSPM := by linarith [jinThreeSPM_mem.1]
  have : N / (N + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  nlinarith

/-- For the three independent buyers `jinThreeLaws`, `ENNReal.ofReal jinThreeSPM` is at
most the sequential posted-price benchmark. This is a lower bound, not an equality or an
attainment statement. -/
theorem ofReal_jinThreeSPM_le_benchmark :
    ENNReal.ofReal jinThreeSPM ≤ sequentialPostedPriceBenchmark jinThreeLaws := by
  have hle : ∀ N : ℝ, 0 ≤ N →
      ENNReal.ofReal (N / (N + 1) * jinThreeSPM) ≤
        sequentialPostedPriceBenchmark jinThreeLaws := by
    intro N hN
    have hp : ∀ i, 0 ≤ jinThreeOffers N i := by
      intro i; fin_cases i
      · exact hN
      · norm_num [jinThreeOffers]
      · exact (show (0 : ℝ) ≤ 16797 / 20000 by norm_num).trans jinThreeV₂_mem.1.le
    rw [← jinThree_offerRevenue hN]
    exact (ofReal_sequentialPostedPriceRevenue_le_benchmarkAt _ 1 hp).trans
      (sequentialPostedPriceBenchmarkAt_le _ 1)
  have hlim : Tendsto (fun N : ℝ => ENNReal.ofReal (N / (N + 1) * jinThreeSPM)) atTop
      (𝓝 (ENNReal.ofReal (1 * jinThreeSPM))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.mul_const _ ?_)
    have : Tendsto (fun N : ℝ => 1 - 1 / (N + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_id))
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with N hN
    field_simp
    ring
  rw [one_mul] at hlim
  exact le_of_tendsto hlim ((eventually_ge_atTop 0).mono hle)

/-! ## The proved bound: sequential posted prices versus anonymous reserves -/

/-- **Sequential posted prices versus anonymous reserves.** Each of `jinThreeLaws` has a
concave raw revenue curve on `(0, 1]`. For their independent product, `533/250` times the
anonymous-reserve benchmark is strictly less than the sequential posted-price benchmark.
Theorem 3 in Jin, Lu, Tang and Xiao (arXiv:1804.00480v2, §5) compares a different numerator,
optimal-auction revenue, which is not computed here. -/
theorem jinThree_benchmark_gap :
    (∀ i, IsRegular (jinThreeLaws i)) ∧
    ENNReal.ofReal (533 / 250) * anonymousReserveBenchmark jinThreeLaws <
      sequentialPostedPriceBenchmark jinThreeLaws := by
  refine ⟨isRegular_jinThreeLaws, ?_⟩
  refine lt_of_le_of_lt (mul_le_mul' le_rfl jinThree_reserveBenchmark_mem.2) ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine lt_of_lt_of_le ?_ ofReal_jinThreeSPM_le_benchmark
  have := jinThreeSPM_mem.1
  rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
  linarith

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
