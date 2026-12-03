/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.Cusp
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.AlgebraicCuspUnits

/-!
# The differential equation on the algebraic cusp

For a normalized multiplier on the degree-29 Russell curve, the pulled-back Gauss equation
identifies its period ratio and gives Ramanujan’s evaluation at the complementary point.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103
open Selector MathlibExt.Analysis.Ramanujan Guillera1103.Russell29 Legendre14 Set Filter Real
open scoped Topology

/- A local algebraic verification of the differential equation suffices for the 1103 identity. -/
theorem hasSum_1103_of_branch_ode
    (ode : ∀ A N : ℝ → ℝ, AnalyticAt ℝ A 0 → AnalyticAt ℝ N 0 → A 0 = 0 → N 0 = 1 →
      (∀ᶠ x in 𝓝[>] (0:ℝ), P (Real.sqrt (A x*x)) (Real.sqrt ((1-A x)*(1-x))) = 0 ∧
        0 < A x ∧ A x < 1 ∧ 0 < deriv A x ∧ 0 < N x ∧
        N x^2*(x*(1-x)*deriv A x) = 29*(A x*(1-A x))) →
      Tendsto (fun t => A t/t^29) (𝓝[>] 0) (𝓝 ((64:ℝ)^28)⁻¹) →
      ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt (fun t => t*(1-t)*deriv N t)
        (3/16*(N x-29*deriv A x/N x)) x) :
    HasSum (fun n : ℕ => (2*Real.sqrt 2/9801)*ramanujan1103Term n) Real.pi⁻¹ := by
  obtain ⟨A,N,hA,hN,A0,N0,hcond,hA0,hnorm,hd0⟩ := normalized_cusp_data
  have hh := ode A N hA hN A0 N0 hcond hnorm
  have hcusp : Tendsto (fun t => ratio t - (1 / (Real.sqrt 2*Real.pi)) *
      (Real.log 64-Real.log t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ratio, div_eq_mul_inv, one_mul, mul_comm] using Legendre14.tendsto_cusp
  have hN0 : Tendsto N (𝓝[>] 0) (𝓝 1) :=
      by simpa [N0] using hN.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have han : ∀ᶠ x in 𝓝[>] (0:ℝ), AnalyticAt ℝ A x ∧ AnalyticAt ℝ N x :=
    (hA.eventually_analyticAt.and hN.eventually_analyticAt).filter_mono nhdsWithin_le_nhds
  have hg := (hcond.and hh).and han
  obtain ⟨b,hb,he⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset (show (0:ℝ)<1 by norm_num)).mp hg
  exact hasSum_ramanujan1103_of_cusp_ode hb.1 hb.2 A (deriv A) N (deriv N)
    (fun x hx => ⟨(he hx).1.1.2.1,(he hx).1.1.2.2.1⟩)
    (fun x hx => (he hx).2.1.differentiableAt.hasDerivAt)
    (fun x hx => (he hx).2.2.differentiableAt.hasDerivAt)
    (fun x hx => (he hx).1.1.2.2.2.2.2) (fun x hx => (he hx).1.2) hA0 hN0 hd0 hcusp hnorm
    (fun x hx => (he hx).1.1.1)

end Ramanujan1103

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
