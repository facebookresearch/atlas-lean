/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Analytic.MvTaylorSeries
public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.Basic

/-!
# Taylor series at the origin of `ℂⁿ` as general multivariate Taylor series

For `f : (Fin n → ℂ) → ℂ`, the homogeneous parts `taylorHomogeneousPart f k`, the coefficients
`taylorCoeff f m` and the Taylor series `taylorSeries f` of `MathlibExt.SeveralComplexVariables`
are the general `mvTaylorTerm k f 0`, the coefficients of `mvTaylorSeries f 0` and
`mvTaylorSeries f 0`. The Taylor ring homomorphism `holomorphicGerms.taylorMap` sends the germ of a
function `f` analytic at `0` to `mvTaylorSeriesAlgHom 0 ⟨f, hf⟩`.
-/

@[expose] public section

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ}

/-- The homogeneous part of degree `k` of the Taylor expansion of `f` at `0` is the general
homogeneous Taylor term: `taylorHomogeneousPart f k = mvTaylorTerm k f 0`. -/
theorem taylorHomogeneousPart_eq_mvTaylorTerm (f : (Fin n → ℂ) → ℂ) (k : ℕ) :
    taylorHomogeneousPart f k = mvTaylorTerm k f 0 :=
  MvPolynomial.funext fun z ↦ by rw [eval_taylorHomogeneousPart, eval_mvTaylorTerm]

/-- The Taylor coefficient of `f` at `m` is the coefficient at `m` of the general homogeneous
Taylor term of degree `m.degree` at `0`: `taylorCoeff f m = (mvTaylorTerm m.degree f 0).coeff m`. -/
theorem taylorCoeff_eq_coeff_mvTaylorTerm (f : (Fin n → ℂ) → ℂ) (m : Fin n →₀ ℕ) :
    taylorCoeff f m = (mvTaylorTerm m.degree f 0).coeff m := by
  rw [← taylorHomogeneousPart_eq_mvTaylorTerm, coeff_taylorHomogeneousPart]
  simp

/-- The Taylor series of `f` at `0` is the general Taylor series at `0`:
`taylorSeries f = mvTaylorSeries f 0`. -/
theorem taylorSeries_eq_mvTaylorSeries (f : (Fin n → ℂ) → ℂ) :
    taylorSeries f = mvTaylorSeries f 0 := by
  ext m
  rw [coeff_taylorSeries, coeff_mvTaylorSeries, taylorCoeff_eq_coeff_mvTaylorTerm]

/-- On the germ of a function `f` analytic at `0`, the Taylor ring homomorphism is the Taylor
series algebra map at `0`: `taylorMap (ofAnalyticAt f hf) = mvTaylorSeriesAlgHom 0 ⟨f, hf⟩`. -/
theorem holomorphicGerms.taylorMap_ofAnalyticAt_eq_mvTaylorSeriesAlgHom
    (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) :
    holomorphicGerms.taylorMap (holomorphicGerms.ofAnalyticAt f hf) =
      mvTaylorSeriesAlgHom 0 ⟨f, hf⟩ := by
  rw [holomorphicGerms.taylorMap_ofAnalyticAt, mvTaylorSeriesAlgHom_apply,
    taylorSeries_eq_mvTaylorSeries]

end MathlibExt.SeveralComplexVariables
