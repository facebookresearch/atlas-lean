/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianMixtureSingleKernelFit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory Real

example {I : Type*} [Fintype I] [Nonempty I] (u w : I → ℝ) (pw : ∀ i, 0 < w i)
    (b : ℝ) (pb : 0 < b) (z a : ℝ) :
    let f := fun x => ∑ i,w i*exp (-b*(x-u i)^2)
    let h := ∑ i,w i*exp (-(b/2)*(z-u i)^2)
    (∫ x,(f x-a*exp (-b*(x-z)^2))^2)=(∫ x,(f x-h*exp (-b*(x-z)^2))^2) → a=h := by
  intro f h same
  have formula := (gaussian_mixture_single_kernel_fit u w pw b pb).1
  have ea := formula z a; have eh := formula z h
  have pos : 0 < sqrt (π/(2*b)) := sqrt_pos.mpr (div_pos pi_pos (by positivity))
  change (∫ x,(f x-a*exp (-b*(x-z)^2))^2)=(∫ x,f x^2)-_*h^2+_*(a-h)^2 at ea
  change (∫ x,(f x-h*exp (-b*(x-z)^2))^2)=(∫ x,f x^2)-_*h^2+_*(h-h)^2 at eh
  rw [same] at ea
  by_contra ne; nlinarith only [ea,eh,mul_pos pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
