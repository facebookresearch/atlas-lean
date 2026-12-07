/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.Contraction
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for contracting systems and the matrix measure

* The matrix measure of `a • 1` is `a`, on `ℝ²` with its sup norm.
* `ẋ = -2x + cos t` on `ℝ` is contracting, by the matrix-measure criterion.
* For `ẋ = -x`, the solutions `t ↦ e^{-t} a` and `t ↦ e^{-t} b` exist, and the criterion's bound
  `|x(t) - y(t)| ≤ e^{-t} |a - b|` holds for them.
-/

@[expose] public section

open Set Filter Topology MathlibExt.Analysis.ODE.Contraction

namespace MathlibExtTest.Analysis.ODE.Contraction

example : matrixMeasure ((-3 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) = -3 :=
  matrixMeasure_smul_one _

/-- The matrix measure of `-a • 1` is a lower bound of every difference quotient. -/
example (a h : ℝ) (hh : 0 < h) :
    -a ≤ (‖(1 : ℝ →L[ℝ] ℝ) + h • (-a) • (1 : ℝ →L[ℝ] ℝ)‖ - 1) / h := by
  have := matrixMeasure_le_quotient ((-a) • (1 : ℝ →L[ℝ] ℝ)) hh
  rwa [matrixMeasure_smul_one] at this

private theorem hasFDerivAt_scalar (k : ℝ) (u : ℝ → ℝ) (t x : ℝ) :
    HasFDerivAt (fun y : ℝ => k * y + u t) (k • (1 : ℝ →L[ℝ] ℝ)) x := by
  exact ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul k).add_const (u t)

private theorem isContractingWith_scalar {k : ℝ} (u : ℝ → ℝ) :
    IsContractingWith (fun x t => k * x + u t) (-k) 1 := by
  have h := isContractingWith_of_matrixMeasure_le (J := fun _ _ => k • (1 : ℝ →L[ℝ] ℝ))
    (fun t _ x => hasFDerivAt_scalar k u t x) (fun _ _ => continuous_const)
    (ContinuousLinearEquiv.refl ℝ ℝ) (c := -k) (fun _ _ _ => by simp [matrixMeasure_smul_one])
  simpa using h

/-- `ẋ = -2x + cos t` on `ℝ` is contracting. -/
example : IsContracting (fun (x : ℝ) t => -2 * x + Real.cos t) :=
  ⟨2, two_pos, 1, by simpa using isContractingWith_scalar (k := -2) Real.cos⟩

/-- For `ẋ = -x`, the curves `t ↦ e^{-t} a` are solutions on `[0, ∞)`. -/
theorem isForwardSolution_exp (a : ℝ) :
    IsForwardSolution (fun x _ => -1 * x + 0) 0 (fun t => Real.exp (-t) * a) := by
  intro t _
  refine ((((hasDerivAt_neg t).exp).mul_const a).congr_deriv ?_).hasDerivWithinAt
  ring

/-- The criterion's bound for two explicit solutions of `ẋ = -x`. -/
example (a b t : ℝ) (ht : 0 ≤ t) :
    |Real.exp (-t) * a - Real.exp (-t) * b| ≤ Real.exp (-t) * |a - b| := by
  have h := isContractingWith_scalar (k := -1) (fun _ => (0 : ℝ)) _ _ (isForwardSolution_exp a)
    (isForwardSolution_exp b) t ht
  simpa [Real.norm_eq_abs] using h

end MathlibExtTest.Analysis.ODE.Contraction
