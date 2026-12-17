/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Topology.Order.LocalExtr

@[expose] public section

namespace WantedExt.Analysis.SecondOrderSufficientConditionWanted

/-- **Second-order sufficient condition for a strict local minimum.** Let `f : ℝⁿ → ℝ` be
twice continuously differentiable on a neighborhood of `xStar`. If its first Fréchet derivative
at `xStar` is zero (equivalently, its gradient is zero) and its Hessian is positive definite,
then `xStar` is a strict local minimum. Explicitly, there is `δ > 0` such that
`f xStar < f x` whenever `0 < ‖x - xStar‖ < δ`. The Hessian quadratic form is expressed as
`fderiv ℝ (fderiv ℝ f) xStar h h`; no positive-dimension assumption is needed.

Source: D. P. Bertsekas, *Nonlinear Programming*, MIT 6.252, Spring 2003, Lecture 2,
slide "Sufficient conditions for a local min",
https://ocw.mit.edu/courses/6-252j-nonlinear-programming-spring-2003/8bfcb0cea874f9517661e833dba7b874_6252_slides02.pdf.
The slide supplies the second-order criterion; the neighborhood formulation and vacuous
dimension-zero case follow the ATLAS page. -/
theorem_wanted isStrictLocalMin_of_fderiv_eq_zero_of_posDef (n : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f xStar) (hcritical : fderiv ℝ f xStar = 0)
    (hpos : ∀ h : EuclideanSpace ℝ (Fin n), h ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ f) xStar h h) :
    IsStrictLocalMin f xStar ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        0 < ‖x - xStar‖ → ‖x - xStar‖ < δ → f xStar < f x

end WantedExt.Analysis.SecondOrderSufficientConditionWanted
