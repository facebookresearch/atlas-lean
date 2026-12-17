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
