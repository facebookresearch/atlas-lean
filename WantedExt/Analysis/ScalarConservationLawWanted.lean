/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.ScalarConservationLaw

/-!
# Integral weak solutions of scalar conservation laws

The fact that classical `C¹` solutions of the Cauchy problem for a scalar conservation law
satisfy its integral (distributional) formulation. The definitions are in
`MathlibExt.Analysis.PDE.ScalarConservationLaw`.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

@[expose] public section

namespace MathlibExt.Analysis.ScalarConservationLawWanted

/-- **Classical solutions are integral weak solutions.** Let `n ≥ 1`, `T > 0`, let
`F : ℝ → ℝⁿ` be `C¹` and let `u₀ ∈ L^∞(ℝⁿ)`. Every classical `C¹` solution of the
Cauchy problem `∂ₜu + divₓ F(u) = 0`, `u(·, 0) = u₀` is an integral weak solution,
by integration by parts.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
Section 3.4.1, pp. 137–139; C. M. Dafermos, *Hyperbolic Conservation Laws in
Continuum Physics*, 4th ed., Springer, 2016, Section 4.1 (classical Cauchy
problem), pp. 77–80; Section 4.3 (weak Cauchy problem). -/
theorem_wanted classical_C1_solution_is_integral_weak_solution {n : ℕ} (hn : 1 ≤ n)
    {T : ℝ} (hT : 0 < T) {F : ℝ → E n} (hF : ContDiff ℝ 1 F)
    {u₀ : E n → ℝ} (hu₀ : MemLp u₀ ∞ volume) {u : E n → ℝ → ℝ}
    (hu : IsClassicalC1Solution T F u₀ u) : IsIntegralWeakSolution T F u₀ u

end MathlibExt.Analysis.ScalarConservationLawWanted
