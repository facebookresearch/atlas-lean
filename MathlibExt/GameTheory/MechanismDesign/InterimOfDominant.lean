/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism
public import MathlibExt.GameTheory.MechanismDesign.VirtualWelfare

/-! # From dominant strategies to interim incentive compatibility

A dominant-strategy incentive inequality and an ex-post participation inequality can each be
integrated over a measure `μ` on profiles. The measure need not be finite or normalized; the
assumptions are that `μ`-almost every profile is nonnegative and that the relevant own-report
slices are integrable. The same slice measure is used for every report.

For a product of probability laws these integrals are the usual interim expectations over
the other bidders' types. In that setting the results give Bayesian incentive compatibility
and interim individual rationality. For a correlated law, averaging the overwritten profile
is not conditioning on the bidder's true type.

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58--73: (3.1)--(3.5).
* T. Roughgarden, CS364A lecture notes, Fall 2013, Lecture 5, §3.2 and footnote 3: the notes
  remark, without proof, that Bayesian incentive-compatible mechanisms form a larger class than
  the DSIC ones.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism

open SingleParameter

variable {ι : Type*} [DecidableEq ι] {X : Set (ι → ℝ)}

/-- **Integrated utility.** If bidder `i`'s own-report allocation and payment slices at the
report `s` are integrable, then for every value `v` the integrated allocation times `v` minus
the integrated payment equals the integral of bidder `i`'s ex-post utility at value `v` and
report `s`. -/
theorem mul_interimAlloc_sub_interimPayment (M : QuasilinearMechanism ι X)
    (μ : Measure (ι → ℝ)) (i : ι) (v s : ℝ)
    (hp : Integrable (fun t => M.alloc (Function.update t i s) i) μ)
    (hx : Integrable (fun t => M.pay (Function.update t i s) i) μ) :
    v * interimAlloc μ M.alloc i s - interimPayment μ M.pay i s =
      ∫ t, M.utility i v (Function.update t i s) ∂μ := by
  unfold interimAlloc interimPayment utility
  rw [integral_sub (hp.const_mul v) hx, integral_const_mul]

/-- **Integrating the dominant-strategy inequalities.** If `M` is DSIC, `μ`-almost every
profile is nonnegative, `0 ≤ a`, and bidder `i`'s own-report allocation and payment slices are
integrable at every report in `[a, b]`, then bidder `i`'s integrated rules are incentive
compatible on `[a, b]`. For a product of probability laws these are the bidder's Bayesian interim
rules. -/
theorem isIncentiveCompatibleOn_interim_of_isDSIC (M : QuasilinearMechanism ι X)
    (hM : M.IsDSIC) (μ : Measure (ι → ℝ)) (hμ : ∀ᵐ t ∂μ, ∀ j, 0 ≤ t j) {a b : ℝ}
    (ha : 0 ≤ a) (i : ι)
    (hp : ∀ s ∈ Icc a b, Integrable (fun t => M.alloc (Function.update t i s) i) μ)
    (hx : ∀ s ∈ Icc a b, Integrable (fun t => M.pay (Function.update t i s) i) μ) :
    IsIncentiveCompatibleOn (interimAlloc μ M.alloc i) (interimPayment μ M.pay i) a b := by
  intro s hs v hv
  rw [truthfulUtility, mul_interimAlloc_sub_interimPayment M μ i v s (hp s hs) (hx s hs),
    mul_interimAlloc_sub_interimPayment M μ i v v (hp v hv) (hx v hv)]
  refine integral_mono_ae ?_ ?_ ?_
  · exact ((hp s hs).const_mul v).sub (hx s hs)
  · exact ((hp v hv).const_mul v).sub (hx v hv)
  · filter_upwards [hμ] with t ht
    exact hM i v s t (ha.trans hv.1) (ha.trans hs.1) ht

/-- **Integrated ex-post individual rationality.** If `M` is ex-post individually rational,
`μ`-almost every profile is nonnegative, `0 ≤ v`, and bidder `i`'s own-report allocation and
payment slices at the report `v` are integrable, then bidder `i`'s integrated truthful utility
at `v` is nonnegative. When `μ` is a product of probability laws, this is interim individual
rationality for the bidder of type `v`. -/
theorem truthfulUtility_interim_nonneg_of_isIndividuallyRational (M : QuasilinearMechanism ι X)
    (hM : M.IsIndividuallyRational) (μ : Measure (ι → ℝ)) (hμ : ∀ᵐ t ∂μ, ∀ j, 0 ≤ t j)
    (i : ι) {v : ℝ} (hv : 0 ≤ v)
    (hp : Integrable (fun t => M.alloc (Function.update t i v) i) μ)
    (hx : Integrable (fun t => M.pay (Function.update t i v) i) μ) :
    0 ≤ truthfulUtility (interimAlloc μ M.alloc i) (interimPayment μ M.pay i) v := by
  rw [truthfulUtility, mul_interimAlloc_sub_interimPayment M μ i v v hp hx]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hμ] with t ht
  exact hM i v t hv ht

end MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism
