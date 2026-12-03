/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.CuspNormalization

/-! # Recovering the algebraic cusp input from the first integral of the period equation

The additive integration constant is fixed by the regularized period at zero, not by numerical
comparison or by finitely many coefficients. -/

@[expose] public section

namespace Ramanujan1103.Selector
open Filter Set Legendre14 Real
open scoped Topology
noncomputable section

/-- If an algebraic function with the correct cusp normalization solves the hypergeometric
pullback, its polynomial holds on the whole analytic period branch. -/
theorem polynomial_on_true_branch {P : ℝ → ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hP : ∀ z : ℝ × ℝ, AnalyticAt ℝ (fun w : ℝ × ℝ => P w.1 w.2) z)
    (A Ad N : ℝ → ℝ) (ha : ∀ x ∈ Ioo (0:ℝ) b, A x ∈ Ioo 0 1)
    (da : ∀ x ∈ Ioo (0:ℝ) b, HasDerivAt A (Ad x) x)
    (ff : ∀ x ∈ Ioo (0:ℝ) b, F x = N x * F (A x))
    (hm : ∀ x ∈ Ioo (0:ℝ) b, N x^2*(x*(1-x)*Ad x) = 29*(A x*(1-A x)))
    (hA0 : Tendsto A (𝓝[>] 0) (𝓝[>] 0))
    (hcusp : Tendsto (fun t => ratio t - (1/(Real.sqrt 2 * Real.pi)) *
      (Real.log 64 - Real.log t)) (𝓝[>] 0) (𝓝 0))
    (hnorm : Tendsto (fun t => A t/t^29) (𝓝[>] 0) (𝓝 ((64:ℝ)^28)⁻¹))
    (hpoly : ∀ x ∈ Ioo (0:ℝ) b, P (Real.sqrt (A x*x)) (Real.sqrt ((1-A x)*(1-x))) = 0) :
    ∀ x ∈ Ioo (0:ℝ) 1, P (coordU x) (coordV x) = 0 :=
  transfer_inverse_cusp_equation hb hb1 hP A ha
    (period_relation_from_cusp hb hb1 A Ad N ha da ff hm hA0 hcusp hnorm) hpoly

end
end Ramanujan1103.Selector
