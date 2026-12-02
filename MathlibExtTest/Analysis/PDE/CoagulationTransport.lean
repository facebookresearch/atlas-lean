/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CoagulationTransport
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for weak solutions of the Smoluchowski coagulation–transport equation

A test function for the depletion term `ψ(x) = (c / 2) x²` of the nested Kingman coalescent
(`e^{-x}`, for which `ψ f'` is bounded although `ψ` is not), the coagulation term of a Dirac
mass, and the constant process `δ₀`, which is a weak solution for every `δ` and a dust solution,
so not a proper one.
-/

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped NNReal

namespace MathlibExtTest.Analysis.PDE.CoagulationTransport

open MathlibExt.Analysis.PDE.CoagulationTransport

/-- `e^{-x}` is a test function for `ψ(x) = (c / 2) x²`: `|e^{-x}| ≤ 1` and
`|ψ(x) (e^{-x})'| = (c / 2) x² e^{-x} ≤ c` on `[0, ∞)`, as `x² ≤ 2 e^x` there. -/
example (c : ℝ) (hc : 0 ≤ c) : IsTestFunction (fun x => c / 2 * x ^ 2) fun x => exp (-x) := by
  refine ⟨by fun_prop, ⟨1, fun x hx => ?_⟩, ⟨c, fun x hx => ?_⟩⟩
  · rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (by linarith)
  · have hd : deriv (fun x => exp (-x)) x = -exp (-x) := by
      simpa using ((hasDerivAt_neg x).exp).deriv
    have hq := quadratic_le_exp_of_nonneg hx
    have he : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    rw [hd, abs_mul, abs_neg, abs_of_pos (exp_pos _), abs_of_nonneg (by positivity)]
    have hx2 : x ^ 2 * exp (-x) ≤ 2 := by
      calc x ^ 2 * exp (-x) ≤ (2 * exp x) * exp (-x) :=
            mul_le_mul_of_nonneg_right (by nlinarith [exp_pos x]) (exp_pos _).le
        _ = 2 := by rw [mul_assoc, mul_comm (exp x), he, mul_one]
    calc c / 2 * x ^ 2 * exp (-x) = c / 2 * (x ^ 2 * exp (-x)) := by ring
      _ ≤ c / 2 * 2 := mul_le_mul_of_nonneg_left hx2 (by positivity)
      _ = c := by ring

/-- The coagulation term of `δ_1` against `f`: `f 2 - f 1`. -/
example (f : ℝ → ℝ) : coagulationTerm (Measure.dirac 1) f = f 2 - f 1 := by
  rw [coagulationTerm_dirac]
  norm_num

/-- The constant process `δ₀` is a weak solution with initial condition `δ₀` for the depletion
term of the nested Kingman coalescent, whatever the inverse population size. -/
example (c δ : ℝ) :
    IsWeakSolution (fun x => c / 2 * x ^ 2) δ diracZero fun _ => diracZero :=
  isWeakSolution_dirac_zero (by simp) δ

/-- The constant process `δ₀` is a dust solution in infinite population, hence not a proper
one. -/
example (c : ℝ) :
    IsDustSolution (fun x => c / 2 * x ^ 2) (fun _ => diracZero) ∧
      ¬IsProperSolution (fun x => c / 2 * x ^ 2) fun _ => diracZero :=
  ⟨isDustSolution_dirac_zero (by simp), fun h => h.2 tendsto_const_nhds⟩

end MathlibExtTest.Analysis.PDE.CoagulationTransport
