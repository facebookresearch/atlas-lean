/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VirtualRevenueSupport

/-! # Payment is at most virtual revenue under Bayesian incentive compatibility

`integral_payment_le_virtualRevenue_ae` takes Bayesian incentive compatibility in the form
"for almost every type, no report in `[0, ∞)` is better", with individual rationality and
`Q ∈ [0, 1]` at almost every type: the good types form a carrier and the support version
applies. It states the bound with an allocation cap `M ≥ 0` (`Q ≤ M` at almost every type).

The weaker form "for almost every pair `(s, t)`" does not reduce to this one by Fubini: a set
null for the product law need not avoid `S × S` for any carrier `S`. For the uniform law, the
pairs with rational nonzero difference are product-null, yet every carrier contains such a pair
(Steinhaus' theorem; this remark is not formalized). So that argument does not produce a carrier
on which truthfulness holds pointwise, and that form is not covered here.

The hypotheses are on the single-agent interim pair `(Q, P)`. Measurability of the set of good
types is not needed: a carrier only has to have a null complement.
-/

@[expose] public section

open Set MeasureTheory Filter
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **Payment is at most virtual revenue, Bayesian incentive compatibility.** Let `μ` be a
probability law with `μ (Iio 0) = 0` whose curve `R` is concave on `(0, 1]`. Suppose that at
`μ`-almost every type `t` truthful reporting is at least as good as every report `s ≥ 0`, the
truthful utility is nonnegative and `Q t ∈ [0, 1]`; that `P` is integrable under `μ`; and that
`0 ≤ M` with `Q ≤ M` at almost every type. Then
`∫ P dμ ≤ r₀ · M + ∫_{(0, 1]} R'(q) Q(quantilePrice μ q) dq`. The carrier is the set of good
types. This is the "almost every type, every report" form; the weaker form "almost every pair of
type and report" is not covered (see the module note). -/
theorem integral_payment_le_virtualRevenue_ae (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ)
    {Q P : ℝ → ℝ}
    (hIC : ∀ᵐ t ∂μ, ∀ s, 0 ≤ s → t * Q s - P s ≤ truthfulUtility Q P t)
    (hQ : ∀ᵐ t ∂μ, Q t ∈ Icc (0 : ℝ) 1) (hIR : ∀ᵐ t ∂μ, 0 ≤ truthfulUtility Q P t)
    (hP : Integrable P μ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ᵐ t ∂μ, Q t ≤ M) :
    ∫ t, P t ∂μ ≤ limitAtZero (revenueCurve μ) * M +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve μ) q * Q (quantilePrice μ q) := by
  have hpos : ∀ᵐ t ∂μ, 0 ≤ t := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact h0
  set S : Set ℝ := {t | 0 ≤ t ∧ (∀ s, 0 ≤ s → t * Q s - P s ≤ truthfulUtility Q P t) ∧
    Q t ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ truthfulUtility Q P t ∧ Q t ≤ M} with hSdef
  have hS : μ Sᶜ = 0 := by
    have : ∀ᵐ t ∂μ, t ∈ S := by
      filter_upwards [hpos, hIC, hQ, hIR, hM] with t h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    exact ae_iff.1 this
  exact integral_payment_le_virtualRevenue_support_of_le h0 hreg hS
    (fun s hs t ht => ht.2.1 s hs.1) (fun t ht => ht.2.2.1) (fun t ht => ht.2.2.2.1) hP hM0
    (fun t ht => ht.2.2.2.2)

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
