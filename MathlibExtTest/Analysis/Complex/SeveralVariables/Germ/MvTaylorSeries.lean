/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.Germ.MvTaylorSeries
meta import Mathlib.Tactic.NormNum

/-!
# Tests for the complex Taylor series at the origin as a general Taylor series

Through the identification with `mvTaylorTerm` and `mvTaylorSeries`, the examples compute complex
Taylor data of `z ↦ z 0 * z 1` on `ℂ²` with the general API: its homogeneous part of degree `2` is
`X 0 * X 1`, its Taylor coefficient at the multi-index `(1, 1)` is `1`, its Taylor series is
`X 0 * X 1`, and the Taylor ring homomorphism sends its germ to `X 0 * X 1`. The complex line
restriction at the origin is the case `x = 0` of the general one.
-/

open MvPolynomial
open MathlibExt.SeveralComplexVariables

namespace MathlibExtTest.SeveralComplexVariables.MvTaylorSeries

theorem analyticAt_coord (i : Fin 2) (x : Fin 2 → ℂ) :
    AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ z i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i).analyticAt x

example (f : (Fin 2 → ℂ) → ℂ) (k : ℕ) : taylorHomogeneousPart f k = mvTaylorTerm k f 0 :=
  taylorHomogeneousPart_eq_mvTaylorTerm f k

example (f : (Fin 2 → ℂ) → ℂ) : taylorSeries f = mvTaylorSeries f 0 :=
  taylorSeries_eq_mvTaylorSeries f

/-- The homogeneous part of degree `2` of `z ↦ z 0 * z 1` is `X 0 * X 1`. -/
theorem taylorHomogeneousPart_mul_coord :
    taylorHomogeneousPart ((fun z : Fin 2 → ℂ ↦ z 0) * fun z ↦ z 1) 2 = X 0 * X 1 := by
  rw [taylorHomogeneousPart_eq_mvTaylorTerm,
    mvTaylorTerm_mul (analyticAt_coord 0 0) (analyticAt_coord 1 0), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [mvTaylorTerm_apply_coord]
  norm_num

/-- The Taylor coefficient of `z ↦ z 0 * z 1` at the multi-index `(1, 1)` is `1`. -/
example : taylorCoeff ((fun z : Fin 2 → ℂ ↦ z 0) * fun z ↦ z 1)
    (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
  have hdeg : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).degree = 2 := by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  rw [taylorCoeff_eq_coeff_mvTaylorTerm, hdeg, ← taylorHomogeneousPart_eq_mvTaylorTerm,
    taylorHomogeneousPart_mul_coord, X, X, monomial_mul_monomial, mul_one, coeff_monomial]
  simp

/-- The Taylor series at the origin of `z ↦ z 0 * z 1` is `X 0 * X 1`. -/
theorem taylorSeries_mul_coord :
    taylorSeries ((fun z : Fin 2 → ℂ ↦ z 0) * fun z ↦ z 1) =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  rw [taylorSeries_eq_mvTaylorSeries,
    mvTaylorSeries_mul (analyticAt_coord 0 0) (analyticAt_coord 1 0),
    mvTaylorSeries_apply_coord, mvTaylorSeries_apply_coord]
  simp

/-- The Taylor ring homomorphism sends the germ of `z ↦ z 0 * z 1` to `X 0 * X 1`. -/
example : holomorphicGerms.taylorMap (holomorphicGerms.ofAnalyticAt
    ((fun z : Fin 2 → ℂ ↦ z 0) * fun z ↦ z 1) ((analyticAt_coord 0 0).mul (analyticAt_coord 1 0))) =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  rw [holomorphicGerms.taylorMap_ofAnalyticAt_eq_mvTaylorSeriesAlgHom, mvTaylorSeriesAlgHom_apply,
    ← taylorSeries_eq_mvTaylorSeries, taylorSeries_mul_coord]

/-- The complex line restriction at the origin is the case `x = 0` of
`AnalyticAt.iteratedDeriv_comp_add_smul`. -/
example {f : (Fin 2 → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) (z : Fin 2 → ℂ) :
    iteratedDeriv k (fun t : ℂ ↦ f (t • z)) 0 = iteratedFDeriv ℂ k f 0 fun _ ↦ z := by
  simpa using hf.iteratedDeriv_comp_add_smul z k

example {f : (Fin 2 → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) (z : Fin 2 → ℂ) :
    iteratedDeriv k (fun t : ℂ ↦ f (t • z)) 0 =
      iteratedDeriv k (fun t : ℂ ↦ f (0 + t • z)) 0 := by
  rw [iteratedDeriv_comp_smul_eq hf, hf.iteratedDeriv_comp_add_smul]

end MathlibExtTest.SeveralComplexVariables.MvTaylorSeries
