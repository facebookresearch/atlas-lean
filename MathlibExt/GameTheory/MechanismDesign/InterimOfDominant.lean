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

A sealed-bid mechanism `M : QuasilinearMechanism ι X` that is dominant-strategy incentive
compatible and individually rational at every nonnegative profile is, after integrating out the
other bids, Bayesian incentive compatible and interim individually rational, in the sense of the
interim allocation and payment rules `SingleParameter.interimAlloc` and
`SingleParameter.interimPayment`. The profile law `μ` is any finite measure under which almost
every profile is nonnegative; it need not be a product. The own-report slices of the allocation
and payment rules must be integrable, so that the interim rules are genuine expectations.

The pointwise inequalities hold at profiles whose `i`-th entry is overwritten by the report;
`Function.update_idem` turns the profile `update t i v` reporting `s` into `update t i s`.

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58--73: (3.1)--(3.5).
* T. Roughgarden, CS364A lecture notes, Fall 2013, Lecture 5: DSIC implies Bayesian incentive
  compatibility.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism

open SingleParameter

variable {ι : Type*} [DecidableEq ι] {X : Set (ι → ℝ)}

/-- **Interim utility as an expectation.** If the own-report slices at `s` are integrable, a
bidder of value `v` reporting `s` gets the expectation of its ex-post utility at the profiles
whose `i`-th entry is `s`. -/
theorem mul_interimAlloc_sub_interimPayment (M : QuasilinearMechanism ι X)
    (μ : Measure (ι → ℝ)) (i : ι) (v s : ℝ)
    (hp : Integrable (fun t => M.alloc (Function.update t i s) i) μ)
    (hx : Integrable (fun t => M.pay (Function.update t i s) i) μ) :
    v * interimAlloc μ M.alloc i s - interimPayment μ M.pay i s =
      ∫ t, M.utility i v (Function.update t i s) ∂μ := by
  unfold interimAlloc interimPayment utility
  rw [integral_sub (hp.const_mul v) hx, integral_const_mul]

/-- **DSIC implies interim incentive compatibility.** Let almost every profile under the finite
measure `μ` be nonnegative, `0 ≤ a`, and the own-report slices of bidder `i` be integrable at
every report in `[a, b]`. If `M` is DSIC, the interim rules of bidder `i` are incentive
compatible on `[a, b]`. -/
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

/-- **Ex-post individual rationality implies interim individual rationality.** Let almost every
profile under `μ` be nonnegative and the own-report slices of bidder `i` at `v ≥ 0` be
integrable. If `M` is individually rational, a truthful bidder of value `v` has nonnegative
interim utility. -/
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
