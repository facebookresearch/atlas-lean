/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.RussellReduction
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.PullbackExtension
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.CuspMultiplier

/-! # The algebraic-pullback route to the Ramanujan 1103 `HasSum` -/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103
open Guillera1103.Russell29 Selector Legendre14 MathlibExt.Analysis.Ramanujan Set Filter Real
open scoped Topology

/- A solution of the pulled-back Gauss equation on the positive algebraic cusp with the stated
normalizations at zero gives Ramanujan’s sum `1/π`. -/
theorem hasSum_ramanujan1103_of_cusp_ode {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (A Ad N Nd : ℝ → ℝ)
    (ha : ∀ x ∈ Ioo (0 : ℝ) b, A x ∈ Ioo 0 1)
    (da : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt A (Ad x) x)
    (dn : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt N (Nd x) x)
    (hm : ∀ x ∈ Ioo (0 : ℝ) b, N x ^ 2 * (x * (1 - x) * Ad x) = 29 * (A x * (1 - A x)))
    (ho : ∀ x ∈ Ioo (0 : ℝ) b,
      HasDerivAt (fun t => t * (1 - t) * Nd t) (3 / 16 * (N x - 29 * Ad x / N x)) x)
    (hA0 : Tendsto A (𝓝[>] 0) (𝓝[>] 0)) (hN0 : Tendsto N (𝓝[>] 0) (𝓝 1))
    (hd0 : Tendsto (fun x => x * (1 - x) * Nd x) (𝓝[>] 0) (𝓝 0))
    (hcusp : Tendsto (fun t => ratio t - (1 / (Real.sqrt 2 * Real.pi)) *
      (Real.log 64 - Real.log t)) (𝓝[>] 0) (𝓝 0))
    (hnorm : Tendsto (fun t => A t / t ^ 29) (𝓝[>] 0) (𝓝 ((64 : ℝ) ^ 28)⁻¹))
    (hpoly : ∀ x ∈ Ioo (0 : ℝ) b, P (Real.sqrt (A x * x)) (Real.sqrt ((1 - A x) * (1 - x))) = 0) :
    HasSum (fun n : ℕ => (2*Real.sqrt 2/9801)*ramanujan1103Term n) Real.pi⁻¹ := by
  have hF := pullback_transform hb1 (show (0:ℝ)<29 by norm_num) A Ad N Nd ha da dn hm ho
    (tendsto_nhds_of_tendsto_nhdsWithin hA0) hN0 hd0
  have hcanon := transfer_inverse_cusp_equation hb hb1 (P := P)
  apply hasSum_ramanujan1103_of_russell_equation
  have hfunc := period_relation_from_cusp hb hb1 A Ad N ha da
    (fun x hx => by simpa [mul_comm] using (hF x hx).symm) hm hA0 hcusp hnorm
  exact hcanon analytic_russell A ha hfunc hpoly

end Ramanujan1103

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
