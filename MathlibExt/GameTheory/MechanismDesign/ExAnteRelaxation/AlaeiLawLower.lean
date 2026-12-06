/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiLawUpper
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiLower
public import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Sharpness of `ρ` for actual independent regular laws

The witnesses of `AlaeiLower` are realized as actual probability laws: every bidder is the
triangular law `triLaw` (`TriangularValueLaw`, the Stieltjes measure with an atom of mass `q̄` at
its top value `v̄`, accepting at equality), with `v̄ > 0` and `0 < q̄ < 1` (`GridParams.value_pos`,
`GridParams.cap_pos`, `GridParams.cap_lt_one`), so no degenerate parameter occurs. For these laws

* the actual expected receipt `∫ anonymousReceipt p d(∏ μ)` is at most `1` at every real price
  `p` (`GridParams.expectedAnonymousRevenue_le_one`), and
* the ex ante relaxation of their raw revenue curves is at least `ρ - ε`.

With `exAnteRevenue_revenueCurve_le_alaeiRho_mul` this gives `isLUB_normalizedExAnteRevenue`:
`ρ = 1 + V(Q⁻¹(1))` is the least upper bound of the ex ante revenue over all finite families of
independent regular laws on `[0, ∞)` whose actual anonymous-pricing revenue is at most `1` at
every price. The construction gives a witness above `ρ - ε` in the weak sense `ρ - ε ≤ e` for
each `ε > 0`; the upper bound separately gives `e ≤ ρ`. No maximizer is asserted.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, “Optimal auctions vs.
anonymous pricing,” arXiv:1507.02615v1, Theorem 1.1 (p. 2); published in *Games and Economic
Behavior* 118 (2019), 494–510. The constant here uses the author version's formula.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Real Set MeasureTheory Finset
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
  (R strictAntiOn_R hasDerivAt_R' tendsto_R_atTop R_pos)
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
  (TriParam triLaw acceptProb_triLaw revenueCurve_triLaw isRegular_triLaw triLaw_Iio_zero
    acceptProb revenueCurve IsRegular anonymousReceipt acceptProb_le_one acceptProb_nonneg)

/-! ### Triangular laws accept like `triSale` -/

/-- Parameters for a triangular law with top value `v > 0` and atom mass `0 < q < 1`: the
revenue parameter is `v q / (1 - q)`. The probability measure is `triLaw` of these parameters. -/
noncomputable def triParamOf {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) : TriParam :=
  ⟨v, v * q / (1 - q), hv, div_pos (mul_pos hv hq0) (sub_pos.2 hq1)⟩

theorem acceptProb_triLaw_triParamOf {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    {p : ℝ} (hp : 0 < p) : acceptProb (triLaw (triParamOf hv hq0 hq1)) p = triSale v q p := by
  rw [acceptProb_triLaw]
  simp only [triParamOf, triSale, max_eq_left hp.le]
  split_ifs
  · rfl
  · have h1 : 0 < 1 - q := sub_pos.2 hq1
    field_simp

theorem revenueCurve_triLaw_triParamOf {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    revenueCurve (triLaw (triParamOf hv hq0 hq1)) q = v * q := by
  rw [revenueCurve_triLaw _ hq0 hq1.le]
  simp only [triParamOf]
  have h1 : 1 - q ≠ 0 := (sub_pos.2 hq1).ne'
  rw [div_mul_cancel₀ _ h1, min_self]

/-! ### Strict positivity of the grid instance -/

section Grid

variable {U us δ ζ : ℝ} {m : ℕ} (H : GridParams U us δ ζ m)
include H

theorem GridParams.base_pos {k : ℕ} (hk : k < m) : 0 < gridBase U us m k := by
  have h1 := H.one_lt_point (show k + 1 ≤ m by omega)
  have hlt : gridPoint U us m (k + 1) < gridPoint U us m k := by
    rw [GridParams.point_succ]; linarith [H.h_pos]
  have hinc : 0 < R (gridPoint U us m (k + 1)) - R (gridPoint U us m k) :=
    sub_pos.2 (strictAntiOn_R h1 (lt_trans h1 hlt) hlt)
  unfold gridBase
  linarith [add_one_lt_exp hinc.ne']

theorem GridParams.cap_pos (i : Fin (m + 1)) : 0 < gridCap U us δ ζ m i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa [gridCap] using H.δ_pos
  · simp only [gridCap, Fin.cons_succ]
    have hθ : 0 < (1 - 2 * ζ) ^ 2 := by nlinarith [H.ζ_le]
    have hu := H.one_lt_point (show k.val + 1 ≤ m by omega)
    exact div_pos (mul_pos hθ (H.base_pos k.isLt)) (by linarith)

theorem GridParams.cap_lt_one (i : Fin (m + 1)) : gridCap U us δ ζ m i < 1 := (H.cap_mem i).2

theorem GridParams.value_pos (i : Fin (m + 1)) : 0 < gridValue U us δ m i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [gridValue, Fin.cons_zero]
    linarith [H.top_ge_U, H.us_lt_U, H.one_lt_us]
  · simp only [gridValue, Fin.cons_succ]
    linarith [H.one_lt_point (show k.val + 1 ≤ m by omega)]

/-- For parameters satisfying `GridParams`, bidder `i` has the triangular probability law
with positive top value `gridValue U us δ m i` and atom mass `gridCap U us δ ζ m i ∈ (0, 1)`.
The grid has `m + 1` bidders. -/
noncomputable def GridParams.law (i : Fin (m + 1)) : ProbabilityMeasure ℝ :=
  ⟨triLaw (triParamOf (H.value_pos i) (H.cap_pos i) (H.cap_lt_one i)), inferInstance⟩

theorem GridParams.law_Iio_zero (i : Fin (m + 1)) : (H.law i : Measure ℝ) (Iio 0) = 0 :=
  triLaw_Iio_zero _

theorem GridParams.law_isRegular (i : Fin (m + 1)) : IsRegular (H.law i : Measure ℝ) :=
  isRegular_triLaw _

/-- **The grid respects the unit receipt bound.** For any `GridParams` instance and every real
common price `p`, the expected anonymous receipt under the product of its `m + 1` triangular
laws is at most `1`. A buyer accepts when its value equals the price. -/
theorem GridParams.expectedAnonymousRevenue_le_one (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => (H.law i : Measure ℝ)) ≤ 1 := by
  rw [expectedAnonymousRevenue_eq_priceRev]
  rcases le_or_gt p 0 with hp | hp
  · -- a nonpositive price earns at most `0`
    unfold priceRev
    have : ∏ i, (1 - acceptProb (H.law i : Measure ℝ) p) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => sub_nonneg.2 (acceptProb_le_one p))
        fun i _ => by linarith [acceptProb_nonneg (μ := (H.law i : Measure ℝ)) p]
    nlinarith
  · have heq : (fun i => acceptProb (H.law i : Measure ℝ) p) =
        fun i => triSale (gridValue U us δ m i) (gridCap U us δ ζ m i) p := by
      funext i
      exact acceptProb_triLaw_triParamOf _ _ _ hp
    rw [heq]
    exact H.feasible p hp

/-- **Lower bound for the ex ante revenue of the grid.** For a `GridParams U us δ ζ m`
instance, the ex ante relaxation of the raw revenue curves of its `m + 1` triangular laws is
at least `1 - δ + (1 - 2 ζ)² (R(us) - R(U))`. The grid capacities witness a feasible objective;
the conclusion bounds the supremum, not just that one objective. -/
theorem GridParams.exAnteRevenue_law_ge :
    1 - δ + (1 - 2 * ζ) ^ 2 * (R us - R U) ≤
      exAnteRevenue (fun i => revenueCurve (H.law i : Measure ℝ)) := by
  have hbdd : BddAbove (exAnteValues fun i => revenueCurve (H.law i : Measure ℝ)) := by
    refine ⟨alaeiRho * 1, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact sum_revenueCurve_le_alaeiRho_mul (fun i => (H.law i : Measure ℝ)) H.law_Iio_zero
      H.law_isRegular (fun p _ => H.expectedAnonymousRevenue_le_one p) hq
  have hfeas : IsExAnteFeasible (gridCap U us δ ζ m) := ⟨fun i => (H.cap_pos i).le, H.capacity⟩
  refine H.revenue.trans (le_of_eq_of_le ?_ (sum_le_exAnteRevenue hbdd hfeas))
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (revenueCurve_triLaw_triParamOf _ _ _).symm

end Grid

/-! ### Choosing the parameters -/

/-- For every `ε > 0`, there are parameters `U, us, δ, ζ` and a finite grid size `m`
satisfying `GridParams` for which `ρ - ε ≤ 1 - δ + (1 - 2 ζ)² (R(us) - R(U))`. This is a
lower estimate for the explicitly constructed objective. -/
theorem exists_gridParams_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ (U us δ ζ : ℝ) (m : ℕ), GridParams U us δ ζ m ∧
      alaeiRho - ε ≤ 1 - δ + (1 - 2 * ζ) ^ 2 * (R us - R U) := by
  set ps := alaeiThreshold
  have hps := one_lt_alaeiThreshold
  have hcont : ContinuousAt R ps := (hasDerivAt_R' hps).continuousAt
  obtain ⟨η, hη, hηV⟩ := Metric.continuousAt_iff.1 hcont (ε / 4) (by positivity)
  set us := ps + η / 2
  have hus : 1 < us := by simp only [us]; linarith
  have hVus : R ps - ε / 4 ≤ R us := by
    have := hηV (x := us) (by
      simp only [us, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη)]; linarith)
    rw [Real.dist_eq] at this
    linarith [neg_abs_le (R us - R ps)]
  set κ := 1 - alaeiQ us
  have hκ : 0 < κ := by
    have := strictAntiOn_alaeiQ hps hus (show ps < us by simp only [us]; linarith)
    rw [alaeiQ_alaeiThreshold] at this
    simp only [κ]; linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (tendsto_R_atTop.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))
  set U := max (us + 1) N
  have hU : us < U := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hVU : R U ≤ ε / 4 := (hN U (le_max_right _ _)).le
  set B := us / (us ^ 2 - 1)
  have hB : R us ≤ B := alaeiV_le hus
  have hB0 : 0 < B := div_pos (by linarith) (sq_sub_one_pos hus)
  set ζ := min (min (κ / 9) (ε / (16 * (B + 1)))) (1 / 4)
  have hζ0 : 0 < ζ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hζκ : ζ ≤ κ / 9 := (min_le_left _ _).trans (min_le_left _ _)
  have hζε : ζ ≤ ε / (16 * (B + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hζ4 : ζ ≤ 1 / 4 := min_le_right _ _
  set C := 2 / (us ^ 2 - 1)
  have hC : 0 < C := div_pos two_pos (sq_sub_one_pos hus)
  obtain ⟨m, hm⟩ := exists_nat_gt ((U - us) * (1 + C) / ζ)
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (div_pos (mul_pos (by linarith) (by linarith)) hζ0) hm
    exact_mod_cast this
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmesh : (U - us) / m * (1 + C) ≤ ζ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hmR]
    rw [div_lt_iff₀ hζ0] at hm
    linarith
  set δ := min (min (κ / 3) (ε / 4)) (1 / (U + 1))
  have hU1 : 0 < U + 1 := by linarith
  have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδκ : δ ≤ κ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hh0 : 0 < (U - us) / m := div_pos (by linarith) hmR
  have H : GridParams U us δ ζ m := by
    refine ⟨hus, hU, hm0, hζ0, hζ4, ?_, ?_, hδ0, min_le_right _ _, ?_⟩
    · nlinarith
    · nlinarith
    · have hQ : alaeiQ us = 1 - κ := by simp only [κ]; ring
      rw [hQ]
      have hκ1 : κ ≤ 1 := by simp only [κ]; linarith [alaeiQ_pos hus]
      have : (1 + ζ) ^ 2 ≤ 1 + κ / 3 := by nlinarith
      nlinarith
  refine ⟨U, us, δ, ζ, m, H, ?_⟩
  have hX0 : 0 ≤ R us - R U :=
    sub_nonneg.2 (strictAntiOn_R.antitoneOn hus (lt_trans hus hU) hU.le)
  have hθ : 1 - 4 * ζ ≤ (1 - 2 * ζ) ^ 2 := by nlinarith
  have hζB : 4 * ζ * B ≤ ε / 4 := by
    rw [le_div_iff₀ (by positivity)] at hζε
    nlinarith
  have hXB : R us - R U ≤ B := by linarith [(R_pos (lt_trans hus hU)).le]
  unfold alaeiRho
  nlinarith [mul_le_mul_of_nonneg_right hθ hX0, mul_le_mul_of_nonneg_left hXB hζ0.le]

/-! ### The supremum over actual laws -/

/-- The set of ex ante revenues of the raw curves of finite families of independent probability
laws on `[0, ∞)` with concave raw revenue curves on `(0,1]`. For each family the actual expected
anonymous receipt is at most `1` at every real price. Normalization is by an upper bound, not by
an assertion that any price earns `1`. -/
def normalizedExAnteRevenues : Set ℝ :=
  {e | ∃ (n : ℕ) (ν : Fin n → ProbabilityMeasure ℝ),
    (∀ i, (ν i : Measure ℝ) (Iio 0) = 0) ∧ (∀ i, IsRegular (ν i : Measure ℝ)) ∧
    (∀ p, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => (ν i : Measure ℝ)) ≤ 1) ∧
    e = exAnteRevenue fun i => revenueCurve (ν i : Measure ℝ)}

/-- **Actual laws give an ex ante revenue at least `ρ - ε`.** For each `ε > 0` some finite
family of independent nonnegative regular laws has expected anonymous receipt at most `1` at
every real price and ex ante revenue `e ≥ ρ - ε`. No attaining family is asserted. -/
theorem exists_laws_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ e ∈ normalizedExAnteRevenues, alaeiRho - ε ≤ e := by
  obtain ⟨U, us, δ, ζ, m, H, hge⟩ := exists_gridParams_ge hε
  exact ⟨_, ⟨m + 1, H.law, H.law_Iio_zero, H.law_isRegular, H.expectedAnonymousRevenue_le_one,
    rfl⟩, hge.trans H.exAnteRevenue_law_ge⟩

/-- **Sharpness for actual independent regular laws.** The supremum of ex ante revenues over
finite families of independent probability laws on `[0, ∞)` with concave raw revenue curves on
`(0,1]` and expected anonymous receipt at most `1` at every real common price is
`ρ = 1 + V(Q⁻¹(1))`. This is a least upper bound for a relaxation; no actual mechanism or finite
family is asserted to attain it.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, “Optimal auctions vs.
anonymous pricing,” arXiv:1507.02615v1, Theorem 1.1 (p. 2); published in *Games and Economic
Behavior* 118 (2019), 494–510. The constant here uses the author version's formula. -/
theorem isLUB_normalizedExAnteRevenue : IsLUB normalizedExAnteRevenues alaeiRho := by
  constructor
  · rintro _ ⟨n, ν, h0, hreg, hM, rfl⟩
    have := exAnteRevenue_revenueCurve_le_alaeiRho_mul (fun i => (ν i : Measure ℝ)) h0 hreg
      (M := 1) fun p _ => hM p
    linarith
  · intro b hb
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨e, he, hge⟩ := exists_laws_ge (half_pos hε)
    have := hb he
    linarith

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
