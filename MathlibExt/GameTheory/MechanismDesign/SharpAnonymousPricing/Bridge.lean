/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Mechanism
public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Laws
public import MathlibExt.GameTheory.MechanismDesign.EqualRevenueTriangularAuction

@[expose] public section

/-! # The finite limiting lower bridge for the `Tri(∞)` buyer

In JQ (Fact 1, Main Lemma 1, Example 1) the worst case contains the special buyer
`Tri(∞)`, whose term `r₀(0) = 1` in the Myerson revenue is a limit: its virtual value is `-1`
everywhere and no finite price earns `1` from it. This file proves the finite version of that
term. Offer a price `H ≥ 0` to the `Tri(∞)` buyer first and then run any fixed-order posted price
on the remaining buyers: by `SingleItemPricing.sequentialPostedPriceRevenue_equalRevenue_cons`,
the revenue is `H/(H+1) · (1 + R)`, where `R` is the revenue of the rest.
Hence, for every `ε > 0`, a finite instance and a BIC, interim IR mechanism earn at least
`1 + R - ε`, while this family never reaches `1 + R` when `1 + R > 0`.

For triangular remaining buyers `Tri(vᵢ, qᵢ)` posted at `vᵢ` in index order, `R` is
`∑ᵢ vᵢ qᵢ ∏_{j<i} (1 - qⱼ)`, the right side of JQ Fact 2 (from Jin et al.). So the Bayes
optimum of `{Tri(∞)} ∪ {Tri(vᵢ, qᵢ)}` is at least `1 + ∑ᵢ vᵢ qᵢ ∏_{j<i} (1 - qⱼ)` in the limit;
with the AP bound of JQ Theorem 3 this transfers the published lower family to OPT/AP. -/

open MeasureTheory Set Filter Topology Function

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

variable {m : ℕ}

/-- `triInf` satisfies the canonical shifted equal-revenue law predicate
`SingleItemPricing.IsEqualRevenueLaw triInf 1`. -/
theorem triInf_isEqualRevenueLaw : SingleItemPricing.IsEqualRevenueLaw triInf 1 where
  isProbabilityMeasure := inferInstance
  c_pos := zero_lt_one
  measure_Iio_zero := triInf_nonneg
  acceptProb_eq p hp := by
    change triInf.real (Ici p) = 1 / (p + 1)
    exact triInf_real_Ici hp

variable (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

instance isProbabilityMeasure_cons (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (i : Fin (m + 1)) :
    IsProbabilityMeasure ((Fin.cons μ₀ μ : Fin (m + 1) → Measure ℝ) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (inferInstance : IsProbabilityMeasure μ₀)
  · simpa using (inferInstance : IsProbabilityMeasure (μ j))

private lemma consOrder_one (n : ℕ) :
    SingleItemPricing.consOrder (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i
  refine Fin.cases rfl (fun j => rfl) i

/-- With the `Tri(∞)` buyer first at price `H ≥ 0`: revenue `= H/(H+1) · (1 + R)`, transported
from `SingleItemPricing.sequentialPostedPriceRevenue_equalRevenue_cons` at `c = 1` and identity
order. -/
theorem spm_revenue_cons_triInf {H : ℝ} (hH : 0 ≤ H) (pr : Fin m → ℝ) :
    (spm (Fin.cons H pr : Fin (m + 1) → ℝ)).revenue (Fin.cons triInf μ) =
      H / (H + 1) * (1 + (spm pr).revenue μ) := by
  rw [spm_revenue_eq_canonical, spm_revenue_eq_canonical, ← consOrder_one m]
  exact SingleItemPricing.sequentialPostedPriceRevenue_equalRevenue_cons
    triInf_isEqualRevenueLaw μ 1 pr hH

/-- Finite limiting lower bridge: the `Tri(∞)` buyer adds `1` to any posted-price revenue `R`
of the others, up to every `ε > 0`, with a BIC, interim IR mechanism on a finite instance. -/
theorem exists_candidate_ge_one_add (pr : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : Mechanism (m + 1), M.IsBayesOptimalCandidate (Fin.cons triInf μ) ∧
      1 + (spm pr).revenue μ - ε ≤ M.revenue (Fin.cons triInf μ) := by
  set R := (spm pr).revenue μ
  set H := max 0 ((1 + R) / ε)
  have hH : 0 ≤ H := le_max_left _ _
  refine ⟨spm (Fin.cons H pr), spm_isBayesOptimalCandidate _ _, ?_⟩
  rw [spm_revenue_cons_triInf μ hH]
  have hH1 : 0 < H + 1 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hH1]
  by_cases hR : 0 ≤ 1 + R
  · have : (1 + R) / ε ≤ H := le_max_right _ _
    rw [div_le_iff₀ hε] at this
    nlinarith
  · nlinarith

/-- The family is a limit, not an attainment: for `1 + R > 0` it stays strictly below `1 + R`. -/
theorem spm_revenue_cons_triInf_lt {H : ℝ} (hH : 0 ≤ H) (pr : Fin m → ℝ)
    (hR : 0 < 1 + (spm pr).revenue μ) :
    (spm (Fin.cons H pr : Fin (m + 1) → ℝ)).revenue (Fin.cons triInf μ) <
      1 + (spm pr).revenue μ := by
  rw [spm_revenue_cons_triInf μ hH]
  have : H / (H + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  nlinarith

/-! ## The anonymous price as a Bayes-optimal candidate -/

/-- The constant-price posted mechanism earns `apRevenueAt μ p = p * (1 - ∏ i, leftCDF (μ i) p)`,
transported from `SingleItemPricing.sequentialPostedPriceRevenue_const_eq`. -/
theorem anonymousPrice_revenue {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (p : ℝ) :
    (spm (fun _ : Fin n => p)).revenue μ = apRevenueAt μ p := by
  rw [spm_revenue_eq_canonical, SingleItemPricing.sequentialPostedPriceRevenue_const_eq]
  rfl

/-- `AP(p) ≤ OPT`: every anonymous-pricing revenue is attained by a Bayes-optimal candidate. -/
theorem exists_candidate_revenue_eq_ap {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (p : ℝ) :
    ∃ M : Mechanism n, M.IsBayesOptimalCandidate μ ∧ M.revenue μ = apRevenueAt μ p :=
  ⟨_, spm_isBayesOptimalCandidate μ _, anonymousPrice_revenue μ p⟩

/-! ## Triangular buyers posted at their peaks -/

/-- Revenue of posting `vᵢ` to `Tri(vᵢ, qᵢ)` in index order: `∑ᵢ vᵢ qᵢ ∏_{j<i} (1 - qⱼ)`. -/
theorem spm_revenue_tri (v q : Fin m → ℝ) (hv : ∀ i, 0 < v i) (hq0 : ∀ i, 0 < q i)
    (hq1 : ∀ i, q i < 1) :
    (spm v).revenue (fun i => triLaw (v i) (q i)) =
      ∑ k, v k * q k * ∏ j ∈ Finset.univ.filter (· < k), (1 - q j) := by
  rw [spm_revenue]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [triLaw_real_Ici_self (hv k) (hq0 k) (hq1 k)]
  have hprod : ∏ j ∈ Finset.univ.filter (· < k), (triLaw (v j) (q j)).real (Iio (v j)) =
      ∏ j ∈ Finset.univ.filter (· < k), (1 - q j) :=
    Finset.prod_congr rfl fun j _ => triLaw_leftCDF_self (hv j) (hq0 j) (hq1 j)
  rw [hprod, mul_assoc]

/-- The transferred lower family: the Bayes optimum of `{Tri(∞)} ∪ {Tri(vᵢ, qᵢ)}` (all regular)
is at least `1 + ∑ᵢ vᵢ qᵢ ∏_{j<i} (1 - qⱼ)` up to every `ε > 0`. -/
theorem exists_candidate_tri_lower (v q : Fin m → ℝ) (hv : ∀ i, 0 < v i) (hq0 : ∀ i, 0 < q i)
    (hq1 : ∀ i, q i < 1) {ε : ℝ} (hε : 0 < ε) :
    (∀ i, IsRegular ((Fin.cons triInf (fun i => triLaw (v i) (q i)) :
        Fin (m + 1) → Measure ℝ) i)) ∧
      ∃ M : Mechanism (m + 1),
        M.IsBayesOptimalCandidate (Fin.cons triInf fun i => triLaw (v i) (q i)) ∧
        1 + ∑ k, v k * q k * ∏ j ∈ Finset.univ.filter (· < k), (1 - q j) - ε ≤
          M.revenue (Fin.cons triInf fun i => triLaw (v i) (q i)) := by
  refine ⟨fun i => Fin.cases (by simpa using isRegular_triInf)
    (fun j => by simpa using isRegular_triLaw (hv j) (hq0 j) (hq1 j)) i, ?_⟩
  rw [← spm_revenue_tri v q hv hq0 hq1]
  exact exists_candidate_ge_one_add _ v hε

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
