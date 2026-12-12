/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IntegralBasisAndDifferentOfOddRamifiedTrinomials

open Polynomial MetaMathlibExt

example : Irreducible (X ^ 3 - C 3 * (1 - X ^ 2) : ℚ_[3][X]) := by
  simpa using the_auxiliary_uniformizer_equation_for_the_odd_ternary_family_is_irreducible 1

example : ∃ x : AdjoinRoot (X ^ (2*1+1) - C 3 * (1-X^2)^1 : ℚ_[3][X]), x^3 = 9*x+9 := by
  obtain ⟨x, _, _, _, _, _, hx, _⟩ :=
    the_integral_basis_and_different_of_the_odd_degree_three_adic_nine_x_plus_nine_family 1
      (by decide)
  exact ⟨x, hx⟩
