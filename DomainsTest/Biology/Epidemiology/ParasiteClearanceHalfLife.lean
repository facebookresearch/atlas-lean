/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.ParasiteClearanceHalfLife
import Mathlib.Tactic.Linarith

/-!
# Parasite clearance half-life tests

These tests use an exponential density with lag `3`, rate `2`, and log density `5` at
that lag. They exercise both directions of the halving-time equivalence and the geometric
mean identity for positive and zero Gaussian variance, including a negative population.

Sources: A. P. Phyo, S. Nkhoma, K. Stepniewska, E. A. Ashley, S. Nair, R. McGready et al.,
"Emergence of artemisinin-resistant malaria on the western border of Thailand: a longitudinal
study", The Lancet 379(9830) (2012) 1960–1966, Methods, "Statistical analysis",
https://doi.org/10.1016/S0140-6736(12)60484-X.
-/

namespace DomainsTest.Biology.ParasiteClearanceHalfLife

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathlibExt.Biology.Biophysics.CompartmentKinetics (halfLife)
open WantedExt.Biology.ParasiteClearanceHalfLifeWanted (parasite_clearance_halfLife)

example :
    Real.exp (5 - 2 * ((4 + halfLife 2) - 3)) = Real.exp (5 - 2 * (4 - 3)) / 2 := by
  have h := (parasite_clearance_halfLife
    (P := fun t ↦ Real.exp (5 - 2 * (t - 3)))
    (fun t _ ↦ Real.exp_pos _) (by norm_num) (by norm_num)
    (fun t _ ↦ Real.log_exp _)).1
  have hhalf : 0 < halfLife (2 : ℝ) :=
    div_pos (Real.log_pos (by norm_num)) (by norm_num)
  exact (h 4 (4 + halfLife 2) (by norm_num) (by linarith)).2 rfl

example (t' : ℝ) (ht' : 3 ≤ t')
    (hhalve : Real.exp (5 - 2 * (t' - 3)) = Real.exp (5 - 2 * (4 - 3)) / 2) :
    t' = 4 + halfLife 2 := by
  have h := (parasite_clearance_halfLife
    (P := fun t ↦ Real.exp (5 - 2 * (t - 3)))
    (fun t _ ↦ Real.exp_pos _) (by norm_num) (by norm_num)
    (fun t _ ↦ Real.log_exp _)).1
  exact (h 4 t' (by norm_num) ht').1 hhalve

private theorem log_map_exp (μ : ℝ) (v : ℝ≥0) :
    ((gaussianReal μ v).map Real.exp).map Real.log = gaussianReal μ v := by
  have hcomp : Real.log ∘ Real.exp = id := by
    funext x
    exact Real.log_exp x
  rw [Measure.map_map Real.measurable_log Real.measurable_exp, hcomp, Measure.map_id]

private theorem log_map_neg_exp (μ : ℝ) (v : ℝ≥0) :
    ((gaussianReal μ v).map (fun x ↦ -Real.exp x)).map Real.log = gaussianReal μ v := by
  have hcomp : Real.log ∘ (fun x ↦ -Real.exp x) = id := by
    funext x
    simp only [Function.comp_apply, Real.log_neg_eq_log, Real.log_exp, id_eq]
  rw [Measure.map_map Real.measurable_log (by fun_prop : Measurable (fun x : ℝ ↦ -Real.exp x)),
    hcomp, Measure.map_id]

example : Real.exp (∫ x, Real.log x ∂((gaussianReal 1 4).map Real.exp)) = Real.exp 1 := by
  exact (parasite_clearance_halfLife
    (P := fun t ↦ Real.exp (5 - 2 * (t - 3)))
    (fun t _ ↦ Real.exp_pos _) (by norm_num) (by norm_num)
    (fun t _ ↦ Real.log_exp _)).2 _ 1 4 (log_map_exp 1 4)

example : Real.exp (∫ x, Real.log x ∂((gaussianReal 1 0).map Real.exp)) = Real.exp 1 := by
  exact (parasite_clearance_halfLife
    (P := fun t ↦ Real.exp (5 - 2 * (t - 3)))
    (fun t _ ↦ Real.exp_pos _) (by norm_num) (by norm_num)
    (fun t _ ↦ Real.log_exp _)).2 _ 1 0 (log_map_exp 1 0)

example :
    Real.exp (∫ x, Real.log x ∂((gaussianReal 1 4).map (fun x ↦ -Real.exp x))) =
      Real.exp 1 := by
  exact (parasite_clearance_halfLife
    (P := fun t ↦ Real.exp (5 - 2 * (t - 3)))
    (fun t _ ↦ Real.exp_pos _) (by norm_num) (by norm_num)
    (fun t _ ↦ Real.log_exp _)).2 _ 1 4 (log_map_neg_exp 1 4)

end DomainsTest.Biology.ParasiteClearanceHalfLife
