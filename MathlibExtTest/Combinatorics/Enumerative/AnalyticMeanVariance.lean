/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.AnalyticMeanVariance
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NormNum

/-!
# The analytic mean and variance of a fair coin

The generating function of a fair coin, `f(z) = (1 + z) / 2`, has analytic mean `1 / 2` and
analytic variance `1 / 4`, the mean and variance of the Bernoulli law with parameter `1 / 2`;
by `deriv_log_comp_exp_div`, `1 / 2` and `1 / 4` are also the first and second derivatives at `0`
of `s ↦ log ((1 + e^s) / 2)`.
-/

namespace MetaMathlibExt

open Complex

private theorem deriv_coin : deriv (fun z : ℂ => (1 + z) / 2) = fun _ => 1 / 2 := by
  funext z
  have h : HasDerivAt (fun z : ℂ => (1 + z) / 2) ((0 + 1) / 2) z :=
    ((hasDerivAt_const z (1 : ℂ)).add (hasDerivAt_id z)).div_const 2
  rw [h.deriv]
  norm_num

example : analyticMean (fun z : ℂ => (1 + z) / 2) = 1 / 2 := by
  simp only [analyticMean, deriv_coin]
  norm_num

example : analyticVariance (fun z : ℂ => (1 + z) / 2) = 1 / 4 := by
  simp only [analyticVariance, deriv_coin, deriv_const]
  norm_num

example : deriv (deriv fun s => log ((1 + exp s) / 2)) 0 = 1 / 4 := by
  have h := (deriv_log_comp_exp_div (f := fun z : ℂ => (1 + z) / 2) (by fun_prop)
    (by norm_num)).2
  have h1 : ((1 : ℂ) + 1) / 2 = 1 := by norm_num
  simp only [h1, div_one] at h
  rw [h]
  simp only [analyticVariance, deriv_coin, deriv_const]
  norm_num

end MetaMathlibExt
