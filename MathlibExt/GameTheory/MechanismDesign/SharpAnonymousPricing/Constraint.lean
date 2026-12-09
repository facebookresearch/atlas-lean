/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Laws

@[expose] public section

/-! # The anonymous-pricing constraint after adding the special buyers (JQ §3.1)

Normalize `AP ≤ 1`. JQ add the deterministic buyer `Tri(1,1)` (value `1`), which leaves
`AP(p)` unchanged for `p > 1` and caps it by `p ≤ 1` below, and the buyer `Tri(∞)`. With
`Tri(∞)` present, at a price `p > 1` where every remaining buyer has `Fᵢ(p) > 0`, constraint
(C0) `AP(p) ≤ 1` is equivalent to (C3)
`∑ᵢ ln(1 + (1 - Fᵢ(p))/Fᵢ(p)) ≤ ln(p² / (p² - 1))`, which implies the relaxed constraint (C2)
`∑ᵢ ln(1 + p (1 - Fᵢ(p))/Fᵢ(p)) ≤ R(p)` of Program (P1), via `ln(1 + p x) ≤ p ln(1 + x)`.

These are the exact algebraic steps of §3.1; the reductions (Lemma 2, Main Lemma 1) that make
a worst case contain `Tri(∞)` are not proved here. -/

open MeasureTheory Set Filter Topology Real

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

variable {n : ℕ}

/-- At `p ≥ 0`, AP with the `Tri(∞)` buyer prepended is `p (1 - p/(p+1) ∏ Fᵢ(p))`. -/
theorem apRevenueAt_cons_triInf (μ : Fin n → Measure ℝ) {p : ℝ} (hp : 0 ≤ p) :
    apRevenueAt (Fin.cons triInf μ : Fin (n + 1) → Measure ℝ) p =
      p * (1 - p / (p + 1) * ∏ i, leftCDF (μ i) p) := by
  unfold apRevenueAt
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, triInf_leftCDF hp]

/-- The point mass at `1` (`Tri(1,1)`) does not change AP at prices `p > 1`. -/
theorem apRevenueAt_cons_dirac_one (μ : Fin n → Measure ℝ) {p : ℝ} (hp : 1 < p) :
    apRevenueAt (Fin.cons (Measure.dirac 1) μ : Fin (n + 1) → Measure ℝ) p = apRevenueAt μ p := by
  unfold apRevenueAt
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have : leftCDF (Measure.dirac (1 : ℝ)) p = 1 := by
    unfold leftCDF
    rw [measureReal_def, Measure.dirac_apply_of_mem (show (1 : ℝ) ∈ Iio p from hp)]
    simp
  rw [this, one_mul]

/-- Below `1` every AP revenue is at most `1` when CDF values lie in `[0, 1]`. -/
theorem apRevenueAt_le_one_of_le_one (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : apRevenueAt μ p ≤ 1 := by
  unfold apRevenueAt
  have h0 : 0 ≤ ∏ i, leftCDF (μ i) p :=
    Finset.prod_nonneg fun i _ => measureReal_nonneg
  have : 1 - ∏ i, leftCDF (μ i) p ≤ 1 := by linarith
  have h1 : 0 ≤ 1 - ∏ i, leftCDF (μ i) p := by
    have : ∏ i, leftCDF (μ i) p ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => measureReal_nonneg) (fun i _ => by
        unfold leftCDF; exact measureReal_le_one)
    linarith
  nlinarith

/-- For `F > 0`, `Real.log (1 + (1 - F) / F) = -Real.log F`. -/
lemma log_one_add_div {F : ℝ} (hF : 0 < F) : Real.log (1 + (1 - F) / F) = -Real.log F := by
  have : 1 + (1 - F) / F = F⁻¹ := by field_simp; ring
  rw [this, Real.log_inv]

/-- (C0) ⇔ (C3): with `Tri(∞)` present and all `Fᵢ(p) > 0`, `AP(p) ≤ 1` at `p > 1` is
`∑ᵢ ln(1 + (1 - Fᵢ)/Fᵢ) ≤ ln(p²/(p² - 1))`. -/
theorem apRevenueAt_cons_triInf_le_one_iff (μ : Fin n → Measure ℝ) {p : ℝ} (hp : 1 < p)
    (hF : ∀ i, 0 < leftCDF (μ i) p) :
    apRevenueAt (Fin.cons triInf μ : Fin (n + 1) → Measure ℝ) p ≤ 1 ↔
      ∑ i, Real.log (1 + (1 - leftCDF (μ i) p) / leftCDF (μ i) p) ≤
        Real.log (p ^ 2 / (p ^ 2 - 1)) := by
  have hp0 : 0 < p := by linarith
  have hp21 : 0 < p ^ 2 - 1 := by nlinarith
  set P := ∏ i, leftCDF (μ i) p with hP
  have hPpos : 0 < P := Finset.prod_pos fun i _ => hF i
  rw [apRevenueAt_cons_triInf μ hp0.le]
  simp_rw [log_one_add_div (hF _)]
  rw [Finset.sum_neg_distrib, ← Real.log_prod (fun i _ => (hF i).ne'), ← hP]
  have step1 : p * (1 - p / (p + 1) * P) ≤ 1 ↔ (p ^ 2 - 1) / p ^ 2 ≤ P := by
    have e : p * (1 - p / (p + 1) * P) = (p * (p + 1) - p ^ 2 * P) / (p + 1) := by
      field_simp
    rw [e, div_le_iff₀ (by linarith : (0 : ℝ) < p + 1),
      div_le_iff₀ (by positivity : (0 : ℝ) < p ^ 2)]
    constructor <;> intro h <;> nlinarith
  rw [step1]
  have hq : 0 < (p ^ 2 - 1) / p ^ 2 := by positivity
  rw [← Real.log_le_log_iff hq hPpos, neg_le, ← Real.log_inv, inv_div]

/-- `ln(1 + p x) ≤ p ln(1 + x)` for `p ≥ 1`, `x ≥ 0` (Bernoulli). -/
lemma log_one_add_mul_le {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) :
    Real.log (1 + p * x) ≤ p * Real.log (1 + x) := by
  have hb := one_add_mul_self_le_rpow_one_add (by linarith : (-1 : ℝ) ≤ x) hp
  rw [← Real.log_rpow (by linarith)]
  exact Real.log_le_log (by nlinarith) hb

/-- (C3) ⇒ (C2): the relaxed constraint of Program (P1), `∑ᵢ ln(1 + p(1 - Fᵢ)/Fᵢ) ≤ R(p)`. -/
theorem relaxed_constraint (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {p : ℝ}
    (hp : 1 < p) (hF : ∀ i, 0 < leftCDF (μ i) p)
    (hC0 : apRevenueAt (Fin.cons triInf μ : Fin (n + 1) → Measure ℝ) p ≤ 1) :
    ∑ i, Real.log (1 + p * (1 - leftCDF (μ i) p) / leftCDF (μ i) p) ≤
      AnonymousPricingConstant.R p := by
  have hC3 := (apRevenueAt_cons_triInf_le_one_iff μ hp hF).mp hC0
  have hx : ∀ i, 0 ≤ (1 - leftCDF (μ i) p) / leftCDF (μ i) p := fun i =>
    div_nonneg (by have : leftCDF (μ i) p ≤ 1 := measureReal_le_one; linarith) (hF i).le
  calc ∑ i, Real.log (1 + p * (1 - leftCDF (μ i) p) / leftCDF (μ i) p)
      ≤ ∑ i, p * Real.log (1 + (1 - leftCDF (μ i) p) / leftCDF (μ i) p) :=
        Finset.sum_le_sum fun i _ => by
          rw [mul_div_assoc]; exact log_one_add_mul_le hp.le (hx i)
    _ = p * ∑ i, Real.log (1 + (1 - leftCDF (μ i) p) / leftCDF (μ i) p) := by
        rw [Finset.mul_sum]
    _ ≤ p * Real.log (p ^ 2 / (p ^ 2 - 1)) := mul_le_mul_of_nonneg_left hC3 (by linarith)
    _ = AnonymousPricingConstant.R p := rfl

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
