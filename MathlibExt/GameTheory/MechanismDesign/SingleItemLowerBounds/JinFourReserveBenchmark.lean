/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveTops
public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserve

@[expose] public section

/-! # The best anonymous reserve in Jin et al.'s four-buyer instance

The four buyers of Jin, Lu, Tang and Xiao's instance (`jinFourLaws`) are an equal-revenue buyer
`TRI(∞)`, the triangular buyers `TRI(1.8512, 0.2918)` and `TRI(0.9700, 0.6138)`, and a buyer
with the fixed value `v₃ = 0.7231` (`TRI(0.7231, 1)`). The paper prints these parameters to four
decimals; the instance takes the printed decimals as exact. Lemma 9 of the paper is stated for
finite triangular instances with tops `v₁ ≥ ⋯ ≥ vₙ > 0`, and its proof of Theorem 3 also applies
it with the limiting buyer `TRI(∞)` as a top `v₀ = ∞`. The location theorem used here
(`anonymousReserveBenchmark_eq_tops_max_one`) proves that extension for triangular, point-mass
and one equal-revenue buyer: the anonymous reserve benchmark, the supremum over every reserve
`r ≥ 0`, is the larger of the revenues at the three finite tops and the supremum `1` over
reserves strictly above all finite tops. A reserve equal to a top sells to that top's atom (ties
buy). With the exact revenues at the tops, this gives:

* `jinFour_anonymousReserveBenchmark_eq`: the benchmark is exactly the revenue of the reserve
  `v₃`, so it is attained there;
* `jinFour_anonymousReserveBenchmark_mem`: it lies in `(1.0000063, 1.0000064)`;
* `jinFour_anonymousReserveRevenue_lt_of_gt`: every reserve above `v₃` earns strictly less.

For any such instance with exactly one equal-revenue buyer, a reserve strictly above every
finite top earns strictly less than `1` (`anonymousReserveRevenue_lt_one_of_lt_tops`), and the
benchmark is `1` when no top earns more (`anonymousReserveBenchmark_eq_one_of_tops_le_one`).
For the shape of Jin et al.'s three-buyer
instance, an equal-revenue buyer, a triangular buyer and a point mass below its top
(`threeBuyerLaws`), `threeBuyer_anonymousReserveBenchmark_eq_one` is conditional. Its hypotheses
are two fixed-reserve equalities, that the reserves at the two tops each earn exactly `1`; from
them it concludes the global statement that the benchmark, the supremum over every reserve, is
`1`, and that every reserve strictly above the tops earns less.

Strictly above every finite top two different quantities must be kept apart. For a reserve
`r > v₁` the three finite buyers almost surely have values below `r`, and the second-highest
value almost surely does not exceed `r` (`jinFour_secondTail_high`), so the competition part of
the revenue vanishes. The equal-revenue buyer is then almost surely the only possible winner. It
accepts `r` with probability `1 / (r + 1)`: its law is the shifted equal-revenue law with CDF
`t / (t + 1)`, not the classical Pareto law with tail `1 / t`, under which the price `r` would
earn `1`. So the expected receipt is `r / (r + 1)`
(`jinFour_anonymousReserveRevenue_of_gt_top`); almost surely the receipt is `r` or `0`. These
revenues increase to `1` as `r → ∞`, no reserve strictly above `v₁` attains `1`, and all of them
stay below the benchmark.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X; §5, Theorem 3, the four-buyer instance, and
Lemma 9 (proof in Appendix E) of the author version arXiv:1804.00480v2 (2020). The paper reports
`AR(vᵢ) ≈ 1.0000` for each `i ∈ {0, 1, 2, 3}` and `AR ≈ 1.0000`; this file identifies the best
reserve and brackets its revenue.
-/

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

open ReserveBuyer

section OneEqualRevenue

variable {n : ℕ} [Nonempty (Fin n)] {μ : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
  {kind : Fin n → ReserveBuyer} {i₀ : Fin n}

/-- In a nonempty finite independent market of finite triangular laws, nonnegative point masses
and exactly one limiting law `TRI(∞)`, a nonnegative reserve strictly above every finite top has
expected receipt less than `1`. -/
theorem anonymousReserveRevenue_lt_one_of_lt_tops (hlaw : ∀ i, (kind i).IsLaw (μ i))
    (hi₀ : kind i₀ = equalRevenue) (hone : ∀ j, kind j = equalRevenue → j = i₀) {r : ℝ}
    (hr : 0 ≤ r) (htop : ∀ v ∈ reserveTops kind, v < r) : anonymousReserveRevenue μ r < 1 := by
  rw [anonymousReserveRevenue_eq_of_lt_tops_of_unique hlaw hi₀ hone hr htop, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff one_pos, div_lt_one (by linarith)]
  linarith

/-- For a nonempty finite independent market of the stated buyer kinds, all finite tops
nonnegative, with exactly one limiting buyer (`TRI(∞)`), if every finite top earns at most `1`,
then the anonymous reserve benchmark equals `1`. This equality does not assert attainment. -/
theorem anonymousReserveBenchmark_eq_one_of_tops_le_one (hlaw : ∀ i, (kind i).IsLaw (μ i))
    (hnn : ∀ v ∈ reserveTops kind, 0 ≤ v) (hi₀ : kind i₀ = equalRevenue)
    (hone : ∀ j, kind j = equalRevenue → j = i₀)
    (hle : ∀ v ∈ reserveTops kind, anonymousReserveRevenue μ v ≤ 1) :
    anonymousReserveBenchmark μ = 1 := by
  rw [anonymousReserveBenchmark_eq_tops_max_one hlaw hnn hi₀ hone]
  exact sup_eq_right.2 (iSup₂_le hle)

end OneEqualRevenue

/-- The kinds of the four buyers. -/
noncomputable def jinFourKinds : Fin 4 → ReserveBuyer :=
  ![equalRevenue, tri jinFourθ₁, tri jinFourθ₂, point (7231 / 10000)]

theorem jinFour_isLaw : ∀ i, (jinFourKinds i).IsLaw (jinFourLaws i) := by
  intro i
  fin_cases i
  · exact fun t ht => ⟨triangularInfLaw_real_Iic ht, triangularInfLaw_real_Iio ht⟩
  · rfl
  · rfl
  · exact ⟨by norm_num, rfl⟩

/-- The finite tops are `v₁`, `v₂` and `v₃`. -/
theorem jinFour_reserveTops :
    reserveTops jinFourKinds = {1157 / 625, 97 / 100, 7231 / 10000} := by
  ext v
  simp only [reserveTops, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    Fin.exists_fin_zero, jinFourKinds, ReserveBuyer.tops, jinFourθ₁, jinFourθ₂]
  simp

theorem jinFour_equalRevenue_unique : ∀ j, jinFourKinds j = equalRevenue → j = 0 := by
  intro j hj
  fin_cases j <;> simp_all [jinFourKinds]

theorem jinFour_reserveTops_nonneg : ∀ v ∈ reserveTops jinFourKinds, 0 ≤ v := by
  rw [jinFour_reserveTops]
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> norm_num

theorem jinFour_anonymousReserveRevenue_eq {r : ℝ} (hr : 0 ≤ r) :
    anonymousReserveRevenue jinFourLaws r =
      ENNReal.ofReal (∫ b, reserveReceipt r b ∂Measure.pi jinFourLaws) :=
  anonymousReserveRevenue_eq_ofReal_integral jinFourLaws jinFour_price_le hr

/-- **A best anonymous reserve for the four-buyer instance is `7231/10000`.** The supremum of
expected second-price receipts over all reserves `r ≥ 0` equals the expected receipt at this
reserve. This identifies a maximizing reserve, not a unique maximizer.

Source: Jin, Lu, Tang and Xiao, arXiv:1804.00480v2, §5, proof of Theorem 3. The paper reports
`AR ≈ 1.0000`; the exact conclusion here uses its four-decimal parameters as rational values. -/
theorem jinFour_anonymousReserveBenchmark_eq :
    anonymousReserveBenchmark jinFourLaws =
      ENNReal.ofReal (∫ b, reserveReceipt (7231 / 10000) b ∂Measure.pi jinFourLaws) := by
  rw [anonymousReserveBenchmark_eq_tops_max_one jinFour_isLaw jinFour_reserveTops_nonneg
    (i₀ := 0) rfl jinFour_equalRevenue_unique, jinFour_reserveTops]
  have hsup : (⨆ v ∈ ({1157 / 625, 97 / 100, 7231 / 10000} : Finset ℝ),
      anonymousReserveRevenue jinFourLaws v) =
      anonymousReserveRevenue jinFourLaws (1157 / 625) ⊔
        (anonymousReserveRevenue jinFourLaws (97 / 100) ⊔
          anonymousReserveRevenue jinFourLaws (7231 / 10000)) := by
    rw [Finset.iSup_insert, Finset.iSup_insert, Finset.iSup_singleton]
  rw [hsup, jinFour_anonymousReserveRevenue_eq (by norm_num),
    jinFour_anonymousReserveRevenue_eq (by norm_num),
    jinFour_anonymousReserveRevenue_eq (by norm_num)]
  have h3 := jinFour_reserveRevenue_v₃_mem
  have hord := jinFour_candidates_order
  refine le_antisymm (sup_le (sup_le ?_ (sup_le ?_ le_rfl)) ?_)
    (le_sup_of_le_left (le_sup_of_le_right le_sup_right))
  · exact ENNReal.ofReal_le_ofReal hord.2.le
  · exact ENNReal.ofReal_le_ofReal (hord.1.trans hord.2).le
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [h3.1])

/-- The benchmark lies in `(1.0000063, 1.0000064)`. -/
theorem jinFour_anonymousReserveBenchmark_mem :
    ENNReal.ofReal (10000063 / 10000000) < anonymousReserveBenchmark jinFourLaws ∧
      anonymousReserveBenchmark jinFourLaws < ENNReal.ofReal (10000064 / 10000000) := by
  have h3 := jinFour_reserveRevenue_v₃_mem
  have h0 : 0 < ∫ b, reserveReceipt (7231 / 10000) b ∂Measure.pi jinFourLaws :=
    lt_trans (by norm_num) h3.1
  rw [jinFour_anonymousReserveBenchmark_eq]
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff h0).2 h3.1,
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 h3.2⟩

/-- Strictly above every finite top (`r > v₁`) the expected receipt of the reserve `r` is
`r / (r + 1)`: almost surely the equal-revenue buyer is the only possible winner, and it accepts
`r` with probability `1 / (r + 1)`. -/
theorem jinFour_anonymousReserveRevenue_of_gt_top {r : ℝ} (hr : 1157 / 625 < r) :
    anonymousReserveRevenue jinFourLaws r = ENNReal.ofReal (r / (r + 1)) := by
  refine anonymousReserveRevenue_eq_of_lt_tops_of_unique jinFour_isLaw (i₀ := 0) rfl
    jinFour_equalRevenue_unique (by linarith) fun v hv => ?_
  rw [jinFour_reserveTops] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> linarith

/-- **Every reserve above `v₃` earns strictly less than the benchmark.** -/
theorem jinFour_anonymousReserveRevenue_lt_of_gt {r : ℝ} (hr : 7231 / 10000 < r) :
    anonymousReserveRevenue jinFourLaws r < anonymousReserveBenchmark jinFourLaws := by
  have h3 := jinFour_reserveRevenue_v₃_mem
  have hord := jinFour_candidates_order
  have h0 : 0 < ∫ b, reserveReceipt (7231 / 10000) b ∂Measure.pi jinFourLaws :=
    lt_trans (by norm_num) h3.1
  rw [jinFour_anonymousReserveBenchmark_eq]
  by_cases hr1 : r ≤ 1157 / 625
  · obtain ⟨b, hb, hrb, hle⟩ := exists_top_anonymousReserveRevenue_le jinFour_isLaw
      (by linarith) ⟨1157 / 625, by rw [jinFour_reserveTops]; simp, hr1⟩
    refine hle.trans_lt ?_
    rw [jinFour_reserveTops] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · rw [jinFour_anonymousReserveRevenue_eq (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff h0).2 hord.2
    · rw [jinFour_anonymousReserveRevenue_eq (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff h0).2 (hord.1.trans hord.2)
    · exact absurd hrb (not_le.2 hr)
  · push Not at hr1
    rw [jinFour_anonymousReserveRevenue_of_gt_top hr1, ENNReal.ofReal_lt_ofReal_iff h0]
    have : r / (r + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith [h3.1]

/-! ## Three buyers: an equal-revenue buyer, a triangular buyer and a point mass -/

section ThreeBuyers

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] (θ : TriParam) (c : ℝ)

/-- The ordered triple of value laws `ν`, the finite triangular law with parameters `θ`, and the
point mass at `c`. This definition does not require `ν` to be the limiting law `TRI(∞)`. -/
noncomputable def threeBuyerLaws : Fin 3 → Measure ℝ := ![ν, triLaw θ, Measure.dirac c]

instance (i : Fin 3) : IsProbabilityMeasure (threeBuyerLaws ν θ c i) := by
  fin_cases i
  · change IsProbabilityMeasure ν; infer_instance
  · change IsProbabilityMeasure (triLaw θ); infer_instance
  · change IsProbabilityMeasure (Measure.dirac c); infer_instance

/-- The three buyer kinds in order: the limiting buyer `TRI(∞)`, the finite triangular buyer `θ`,
and the point mass at `c`. -/
noncomputable def threeBuyerKinds : Fin 3 → ReserveBuyer := ![equalRevenue, tri θ, point c]

variable {ν θ c}

omit [IsProbabilityMeasure ν] in
theorem threeBuyer_isLaw (hν : equalRevenue.IsLaw ν) (hc : 0 ≤ c) :
    ∀ i, (threeBuyerKinds θ c i).IsLaw (threeBuyerLaws ν θ c i) := by
  intro i
  fin_cases i
  · exact hν
  · rfl
  · exact ⟨hc, rfl⟩

theorem threeBuyer_reserveTops : reserveTops (threeBuyerKinds θ c) = {θ.v, c} := by
  ext v
  simp only [reserveTops, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    Fin.exists_fin_zero, threeBuyerKinds, ReserveBuyer.tops]
  simp

theorem threeBuyer_equalRevenue_unique :
    ∀ j, threeBuyerKinds θ c j = equalRevenue → j = 0 := by
  intro j hj
  fin_cases j <;> simp_all [threeBuyerKinds]

/-- **Two fixed-reserve equalities imply a global benchmark of `1`.** The buyers are independent:
`ν` has the limiting law `TRI(∞)`, the triangular buyer has parameters `θ`, and the fixed value
satisfies `0 ≤ c < θ.v`. Assume the reserves `θ.v` and `c` each have expected receipt `1`.
Then the supremum of receipts over all nonnegative reserves equals `1`, and every reserve above
`θ.v` has expected receipt strictly below `1`.

Source: Jin, Lu, Tang and Xiao, arXiv:1804.00480v2, §5, proof of Theorem 3. This statement takes
the two fixed-reserve identities as hypotheses; the paper uses them in its three-buyer instance. -/
theorem threeBuyer_anonymousReserveBenchmark_eq_one (hν : equalRevenue.IsLaw ν) (hc : 0 ≤ c)
    (hcv : c < θ.v) (h₁ : anonymousReserveRevenue (threeBuyerLaws ν θ c) θ.v = 1)
    (h₂ : anonymousReserveRevenue (threeBuyerLaws ν θ c) c = 1) :
    anonymousReserveBenchmark (threeBuyerLaws ν θ c) = 1 ∧
      (∀ r, θ.v < r → anonymousReserveRevenue (threeBuyerLaws ν θ c) r < 1) := by
  have hlaw := threeBuyer_isLaw (θ := θ) hν hc
  have hnn : ∀ v ∈ reserveTops (threeBuyerKinds θ c), 0 ≤ v := by
    rw [threeBuyer_reserveTops]
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact θ.v_pos.le
    · exact hc
  refine ⟨anonymousReserveBenchmark_eq_one_of_tops_le_one hlaw hnn (i₀ := 0) rfl
    threeBuyer_equalRevenue_unique fun v hv => ?_, fun r hr =>
      anonymousReserveRevenue_lt_one_of_lt_tops hlaw (i₀ := 0) rfl
        threeBuyer_equalRevenue_unique (θ.v_pos.le.trans hr.le) fun v hv => ?_⟩
  · rw [threeBuyer_reserveTops] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact h₁.le
    · exact h₂.le
  · rw [threeBuyer_reserveTops] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hr
    · exact hcv.trans hr

end ThreeBuyers

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
