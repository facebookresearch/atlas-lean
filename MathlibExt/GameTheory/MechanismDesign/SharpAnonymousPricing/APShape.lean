/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.MainLemmaSteps
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPriceHighPriceLimit
public import MathlibExt.GameTheory.MechanismDesign.EqualRevenueAnonymousPricing

@[expose] public section

/-! # Shape of the anonymous-pricing revenue (JQ Lemmas 9 and 10)

* Lemma 10 (`tendsto_apRevenueAt_atTop`): for independent regular laws,
  `AP(p) → Σᵢ rᵢ(0)` as `p → ∞`; the endpoint masses are the revenue of arbitrarily high prices.
* Lemma 9 (`strictMonoOn_apRevenueAt_lemma2`): for the special buyer `equalRevenueLaw r₀` and
  buyers whose curves have the Lemma 2 shape (linear from `(aᵢ, Rᵢ)` to `(1, 0)`), `AP` is strictly
  increasing on `(0, minᵢ vᵢ]`, `vᵢ = Rᵢ/aᵢ`, provided some buyer has positive mass. The algebraic
  core is `strictMonoOn_equalRevenueAP`: `p ↦ p (1 - ∏ᵢ p/(p + cᵢ))` is strictly increasing on
  `(0, ∞)` when `cᵢ ≥ 0` and some `cᵢ > 0`. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-! ## Lemma 10 -/

/-- **High-price limit of `apRevenueAt` (Lemma 10).** For finite independent laws `μ i` each
satisfying `SharpAnonymousPricing.IsRegular (μ i)`, `apRevenueAt μ p` tends to `∑ i,
revenueCurve (μ i) 0` as `p → ∞`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, Lemma 10. -/
theorem tendsto_apRevenueAt_atTop {n : ℕ} {μ : Fin n → Measure ℝ} (hμ : ∀ i, IsRegular (μ i)) :
    Tendsto (apRevenueAt μ) atTop (𝓝 (∑ i, revenueCurve (μ i) 0)) :=
  SingleItemPricing.tendsto_mul_one_sub_prod (fun i p => leftCDF (μ i) p) _ fun i => (hμ i).2.1

/-! ## Lemma 9 -/

/-- The scalar formula `p * (1 - ∏ i, p / (p + c i))` for scales `c : Fin n → ℝ` at price `p`. -/
noncomputable def equalRevenueAP {n : ℕ} (c : Fin n → ℝ) (p : ℝ) : ℝ :=
  p * (1 - ∏ i, p / (p + c i))

/-- For nonnegative scales `c i ≥ 0`, `equalRevenueAP c` is monotone on `(0, ∞)`. -/
theorem monotoneOn_equalRevenueAP {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    MonotoneOn (equalRevenueAP c) (Ioi 0) :=
  SingleItemPricing.monotoneOn_mul_one_sub_prod_div hc

/-- For nonnegative scales `c i ≥ 0` with at least one `c i > 0`, `equalRevenueAP c` is strictly
increasing on `(0, ∞)`. -/
theorem strictMonoOn_equalRevenueAP {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hpos : ∃ i, 0 < c i) : StrictMonoOn (equalRevenueAP c) (Ioi 0) :=
  SingleItemPricing.strictMonoOn_mul_one_sub_prod_div hc hpos

/-- For `r` continuous on `[0, 1]` with `r(0) ≥ 0`, `0 < a < 1`, `r(q) = r(a) * (1 - q) / (1 -
a)` on `[a, 1]`, `r(a) > 0`, and `0 < p ≤ r(a) / a`, `sellQuantile r p = r(a) / ((1 - a) * p +
r(a))`. -/
theorem sellQuantile_linearTail {r : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (ha0 : 0 < a) (ha1 : a < 1)
    (hlin : ∀ q ∈ Icc a 1, r q = r a * (1 - q) / (1 - a)) (hRpos : 0 < r a) {p : ℝ}
    (hp : 0 < p) (hpv : p ≤ r a / a) : sellQuantile r p = r a / ((1 - a) * p + r a) :=
  SingleItemPricing.sellQuantile_of_linearTail hc h0 ha0 ha1 hlin hRpos hp hpv

/-- **Monotonicity of `apRevenueAt` below the monopoly prices (Lemma 9).** Let `r i` be concave
and continuous on `[0, 1]` with `r i 0 ≥ 0`, `0 < a i < 1`, linear from `(a i, r i (a i))` to
`(1, 0)` with `r i (a i) > 0`, and `r₀ ≥ 0` with `r₀ > 0 ∨ n > 0`. Then `apRevenueAt` for
`Fin.cons (equalRevenueLaw r₀) (fun i => valueLaw (r i))` is strictly increasing on `{p | 0 < p
∧ ∀ i, p ≤ r i (a i) / a i}`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, Lemma 9. -/
theorem strictMonoOn_apRevenueAt_lemma2 {n : ℕ} {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ} {r₀ : ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha0 : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1)
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hRpos : ∀ i, 0 < r i (a i)) (hr₀ : 0 ≤ r₀) (hpos : 0 < r₀ ∨ 0 < n) :
    StrictMonoOn (apRevenueAt (Fin.cons (equalRevenueLaw r₀) fun i => valueLaw (r i) :
        Fin (n + 1) → Measure ℝ)) {p | 0 < p ∧ ∀ i, p ≤ r i (a i) / a i} := by
  set c : Fin (n + 1) → ℝ := Fin.cons r₀ fun i => r i (a i) / (1 - a i) with hcdef
  have hcnn : ∀ i, 0 ≤ c i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [hcdef] using hr₀
    · simp only [hcdef, Fin.cons_succ]
      exact div_nonneg (hRpos j).le (by linarith [ha1 j])
  have hcpos : ∃ i, 0 < c i := by
    rcases hpos with h | h
    · exact ⟨0, by simpa [hcdef] using h⟩
    · refine ⟨Fin.succ ⟨0, h⟩, ?_⟩
      simp only [hcdef, Fin.cons_succ]
      exact div_pos (hRpos _) (by linarith [ha1 ⟨0, h⟩])
  have heq : ∀ p ∈ {p : ℝ | 0 < p ∧ ∀ i, p ≤ r i (a i) / a i},
      apRevenueAt (Fin.cons (equalRevenueLaw r₀) fun i => valueLaw (r i) :
        Fin (n + 1) → Measure ℝ) p = equalRevenueAP c p := by
    rintro p ⟨hp, hpv⟩
    unfold apRevenueAt equalRevenueAP
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, hcdef]; exact leftCDF_equalRevenueLaw hr₀ hp
    · simp only [Fin.cons_succ, hcdef]
      rw [leftCDF_valueLaw (hr j) (hc j) (h0 j),
        sellQuantile_linearTail (hc j) (h0 j) (ha0 j) (ha1 j) (hlin j) (hRpos j) hp (hpv j)]
      have h1a : 0 < 1 - a j := by linarith [ha1 j]
      have hd : 0 < (1 - a j) * p + r j (a j) := by nlinarith [hRpos j]
      field_simp
      ring
  intro x hx y hy hxy
  rw [heq x hx, heq y hy]
  exact strictMonoOn_equalRevenueAP hcnn hcpos hx.1 hy.1 hxy

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
