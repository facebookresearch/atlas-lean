/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianMixtureMissingLocationInformation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory

example {I : Type*} [Fintype I] [Nonempty I] (w m : I → ℝ) (pos : ∀ i,0<w i)
    (mass : (∑ i, w i) = 1) (i j : I) (ne : m i≠m j) :
    let f := fun x => ∑ i,w i*gaussianPDFReal (m i) 1 x
    (∫ x : ℝ,(deriv f x)^2/f x)<1 := by
  intro f; obtain ⟨gap,equiv,_⟩ := gaussian_mixture_missing_location_information w m pos mass
  have neq : (∫ x : ℝ,(deriv f x)^2/f x)≠1 := fun eq => ne (equiv.mp eq i j)
  apply lt_of_le_of_ne _ neq
  have non : 0≤∫ x : ℝ,∑ l,w l*gaussianPDFReal (m l) 1 x*
      (m l-(∑ h,w h*gaussianPDFReal (m h) 1 x*m h)/f x)^2 := by
    apply integral_nonneg; intro x; apply sum_nonneg; intro l _
    exact mul_nonneg (mul_nonneg (pos l).le (gaussianPDFReal_nonneg _ _ _)) (sq_nonneg _)
  change (∫ x : ℝ,(deriv f x)^2/f x)+_=1 at gap; linarith only [gap,non]
