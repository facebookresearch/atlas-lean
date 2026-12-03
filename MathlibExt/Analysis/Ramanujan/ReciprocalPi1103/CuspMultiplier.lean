/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.GlobalPeriodIdentity

/-! # A normalized multiplier at the ramified degree-29 cusp

Cancel the common factor `x^29` *before* forming the multiplier. This gives an analytic square root
of an analytic unit at zero and proves both boundary conditions for the pulled-back Gauss equation.
-/

@[expose] public section

namespace Ramanujan1103.Selector
open Filter Set Real
open scoped Topology
noncomputable section

private theorem sqrt_analytic_one : AnalyticAt ℝ Real.sqrt 1 := by
  have hq : AnalyticAt ℝ (fun t : ℝ => t^2) 1 := analyticAt_id.pow 2
  have hd : deriv (fun t : ℝ => t^2) 1 ≠ 0 := by rw [(hasDerivAt_pow 2 _).deriv]; norm_num
  have := (analyticAt_comp_iff_of_deriv_ne_zero (g := Real.sqrt) hq hd).mp (by
    apply (analyticAt_id (𝕜 := ℝ) (z := 1)).congr
    filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    exact (Real.sqrt_sq ht.le).symm)
  simpa using this

/-- If `A(x) = x^29 * H(x)` with `H(0)>0`, its degree-29 multiplier is nonsingular at zero. -/
theorem cusp_multiplier {A H : ℝ → ℝ} (hH : AnalyticAt ℝ H 0) (hp : 0 < H 0)
    (hA : A =ᶠ[𝓝 0] (fun x => x^29 * H x)) :
    ∃ N : ℝ → ℝ, AnalyticAt ℝ N 0 ∧ N 0 = 1 ∧
      (∀ᶠ x in 𝓝 (0:ℝ), N x^2 * (x*(1-x)*deriv A x) = 29 * A x * (1-A x)) ∧
      Tendsto (fun x => x * (1-x) * deriv N x) (𝓝 0) (𝓝 0) := by
  let D := fun x => 29 * H x + x * deriv H x
  let Q := fun x => 29 * H x * (1-A x) / ((1-x)*D x)
  have D0 : D 0 = 29 * H 0 := by simp [D]
  have A0 : A 0 = 0 := by simpa using hA.eq_of_nhds
  have hD0 : 0 < D 0 := by rw [D0]; positivity
  have hQ0 : Q 0 = 1 := by simp [Q,D0,A0,hp.ne']
  have hDa : AnalyticAt ℝ D 0 := (analyticAt_const.mul hH).add (analyticAt_id.mul hH.deriv)
  have hAa : AnalyticAt ℝ A 0 := ((analyticAt_id.pow 29).mul hH).congr hA.symm
  have hQa : AnalyticAt ℝ Q 0 := (((analyticAt_const.mul hH).mul (analyticAt_const.sub hAa))).div
    ((analyticAt_const.sub analyticAt_id).mul hDa) (by simpa using hD0.ne')
  let N := Real.sqrt ∘ Q
  have hNa : AnalyticAt ℝ N 0 := AnalyticAt.comp (f := Q) (hQ0 ▸ sqrt_analytic_one) hQa
  have hN0 : N 0 = 1 := by simp [N,hQ0]
  have hpos := hQa.continuousAt.eventually (lt_mem_nhds (show 0 < Q 0 by rw [hQ0]; norm_num))
  have hDpos := hDa.continuousAt.eventually (lt_mem_nhds hD0)
  have hD : ∀ᶠ x in 𝓝 (0:ℝ), deriv A x = x^28 * D x := by
    filter_upwards [hH.eventually_analyticAt,eventually_eventually_nhds.mpr hA] with x hh ht
    have d := (((hasDerivAt_pow 29 x).mul hh.differentiableAt.hasDerivAt).congr_of_eventuallyEq ht).deriv
    rw [d]; dsimp [D]; ring
  refine ⟨N,hNa,hN0,?_,?_⟩
  · filter_upwards [hpos,hD,hDpos,hA,gt_mem_nhds (show (0:ℝ)<1 by norm_num)] with x hq hdiff hd ha hx
    have hn : N x^2 = Q x := Real.sq_sqrt hq.le
    rw [hn,hdiff]; dsimp only [Q]
    have h1 : 1-x ≠ 0 := by linarith
    field_simp [hd.ne']; rw [ha]; ring
  · have h : ContinuousAt (fun x : ℝ => x*(1-x)*deriv N x) 0 :=
      (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).mul hNa.deriv.continuousAt
    simpa using h.tendsto

end
end Ramanujan1103.Selector
