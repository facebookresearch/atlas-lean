/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CanonicalLineEhrhartSortedClParametersAreSnn
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for small sorted canonical-line parameters

The theorem applies to positive scalings of degree-four and degree-five polynomials
with distinct interior parameters.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Proposition 5.
-/

namespace MathlibExtTest.Combinatorics.CanonicalLineEhrhartSortedClParametersAreSnn

open Polynomial MetaMathlibExt

noncomputable section

example : IsSNN
    (C (2 : ℂ) * (X ^ 2 + X + C (1 / 2)) * (X ^ 2 + X + C (5 / 2))) := by
  have hd : (C (2 : ℂ) * (X ^ 2 + X + C (1 / 2)) *
      (X ^ 2 + X + C (5 / 2))).natDegree = 4 := by compute_degree!
  apply sorted_cl_parameters_are_snn _ 2 [1 / 2, 5 / 2] 4 hd (by norm_num)
  · norm_num [IsCLWithParameters, hd, clQuadraticProduct, Nat.even_iff]
    ring
  · norm_num [List.pairwise_cons]
  · intro k c hk
    have hklt : k < 2 := by simpa using (List.getElem?_eq_some_iff.mp hk).1
    interval_cases k
    all_goals
      norm_num at hk
      subst c
      norm_num [Nat.odd_iff]

example : IsSNN
    (C (3 : ℂ) * (2 * X + 1) * (X ^ 2 + X + C (3 / 2)) *
      (X ^ 2 + X + C (7 / 2))) := by
  have hd : (C (3 : ℂ) * (2 * X + 1) * (X ^ 2 + X + C (3 / 2)) *
      (X ^ 2 + X + C (7 / 2))).natDegree = 5 := by compute_degree!
  apply sorted_cl_parameters_are_snn _ 3 [3 / 2, 7 / 2] 5 hd (by norm_num)
  · norm_num [IsCLWithParameters, hd, clQuadraticProduct, Nat.even_iff]
    ring
  · norm_num [List.pairwise_cons]
  · intro k c hk
    have hklt : k < 2 := by simpa using (List.getElem?_eq_some_iff.mp hk).1
    interval_cases k
    all_goals
      norm_num at hk
      subst c
      norm_num [Nat.odd_iff]

-- The binomial polynomial `binom(X+2, 3)` has h-star polynomial `t`.
example : hStarCoeff (complexBinomialPolynomial ((3 : ℤ) - (1 : ℕ)) 3) 1 = 1 := by
  simpa using hStarCoeff_complexBinomialPolynomial 3 1 1 (by norm_num)

example : hStarCoeff (complexBinomialPolynomial ((3 : ℤ) - (1 : ℕ)) 3) 2 = 0 := by
  simpa using hStarCoeff_complexBinomialPolynomial 3 1 2 (by norm_num)

end

end MathlibExtTest.Combinatorics.CanonicalLineEhrhartSortedClParametersAreSnn
