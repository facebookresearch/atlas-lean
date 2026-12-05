/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.RussellKBranchODE
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.AlgebraicODEReduction

/-!
# Ramanujan's 1103 sum from the Russell `K` certificate on the algebraic cusp

`hasSum_1103_of_branch_ode` needs the pulled-back Gauss equation for the normalised cusp `(A, N)`;
`branch_ode_of_K` supplies it from `K = 0` on the ordinary `x`-derivatives of `S = A + x`,
`U = A x`. The remaining input is that `K` vanishes on the degree-29 Russell branch.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103
open MathlibExt.Analysis.Ramanujan Legendre14 Set Filter Real
open scoped Topology

/- The `ode` input of `hasSum_1103_of_branch_ode`, from `K = 0` in the graph parameter. -/
theorem branch_ode_of_branch_K
    (hK : ∀ A : ℝ → ℝ, AnalyticAt ℝ A 0 → A 0 = 0 →
      (∀ᶠ x in 𝓝[>] (0:ℝ),
        Guillera1103.Russell29.P (Real.sqrt (A x*x)) (Real.sqrt ((1-A x)*(1-x))) = 0 ∧
        0 < A x ∧ A x < 1 ∧ 0 < deriv A x) →
      Tendsto (fun t => A t/t^29) (𝓝[>] 0) (𝓝 ((64:ℝ)^28)⁻¹) →
      ∀ᶠ x in 𝓝[>] (0:ℝ),
        RussellK (A x + x) (A x * x) (deriv (fun t => A t + t) x)
          (deriv (deriv (fun t => A t + t)) x) (deriv (deriv (deriv (fun t => A t + t))) x)
          (deriv (fun t => A t * t) x) (deriv (deriv (fun t => A t * t)) x)
          (deriv (deriv (deriv (fun t => A t * t))) x) = 0) :
    ∀ A N : ℝ → ℝ, AnalyticAt ℝ A 0 → AnalyticAt ℝ N 0 → A 0 = 0 → N 0 = 1 →
      (∀ᶠ x in 𝓝[>] (0:ℝ),
        Guillera1103.Russell29.P (Real.sqrt (A x*x)) (Real.sqrt ((1-A x)*(1-x))) = 0 ∧
        0 < A x ∧ A x < 1 ∧ 0 < deriv A x ∧ 0 < N x ∧
        N x^2*(x*(1-x)*deriv A x) = 29*(A x*(1-A x))) →
      Tendsto (fun t => A t/t^29) (𝓝[>] 0) (𝓝 ((64:ℝ)^28)⁻¹) →
      ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt (fun t => t*(1-t)*deriv N t)
        (3/16*(N x-29*deriv A x/N x)) x :=
  fun A N hA _ A0 _ hcond hlim =>
    branch_ode_of_K A N hA
      (hcond.mono fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
      (eventually_lt_of_tendsto_div_pow hlim)
      (hK A hA A0 (hcond.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hlim)

/- **Ramanujan's 1103 series from `K = 0` on the algebraic cusp branch.** -/
theorem hasSum_1103_of_branch_K
    (hK : ∀ A : ℝ → ℝ, AnalyticAt ℝ A 0 → A 0 = 0 →
      (∀ᶠ x in 𝓝[>] (0:ℝ),
        Guillera1103.Russell29.P (Real.sqrt (A x*x)) (Real.sqrt ((1-A x)*(1-x))) = 0 ∧
        0 < A x ∧ A x < 1 ∧ 0 < deriv A x) →
      Tendsto (fun t => A t/t^29) (𝓝[>] 0) (𝓝 ((64:ℝ)^28)⁻¹) →
      ∀ᶠ x in 𝓝[>] (0:ℝ),
        RussellK (A x + x) (A x * x) (deriv (fun t => A t + t) x)
          (deriv (deriv (fun t => A t + t)) x) (deriv (deriv (deriv (fun t => A t + t))) x)
          (deriv (fun t => A t * t) x) (deriv (deriv (fun t => A t * t)) x)
          (deriv (deriv (deriv (fun t => A t * t))) x) = 0) :
    HasSum (fun n : ℕ => (2*Real.sqrt 2/9801)*ramanujan1103Term n) Real.pi⁻¹ :=
  hasSum_1103_of_branch_ode (branch_ode_of_branch_K hK)

end Ramanujan1103

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
