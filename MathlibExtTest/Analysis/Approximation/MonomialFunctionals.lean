/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Approximation.MonomialFunctionals

open Set ContinuousMap MeasureTheory unitInterval

-- On a singleton, a functional annihilating the monomials must still be zero.
example (F : C(Icc (2 : ℝ) 2, ℝ) →L[ℝ] ℝ)
    (h : ∀ n : ℕ, F ⟨fun x => (x : ℝ)^n, by fun_prop⟩ = 0) : F = 0 :=
  linearMap_eq_of_monomials (G := 0) h

-- In particular the constant function one has value one, not zero.
example (F : C(I, ℝ) →L[ℝ] ℝ)
    (h : ∀ n : ℕ, F ⟨fun x => (x : ℝ)^n, by fun_prop⟩ = 1 / ((n : ℝ) + 1)) :
    F 1 = 1 := by simpa using eq_integral_of_monomial_values F h 1

-- Nonpolynomial inputs are covered, including the endpoints of the interval.
example (h : ∀ n : ℕ, (∫ x in (0 : ℝ)..1, |x - 1/2| * x^n) = 0) : False := by
  have h0 := eq_zero_of_monomial_integrals (f := fun x => |x - 1/2|) (by fun_prop) h
    1 (by simp)
  norm_num at h0
