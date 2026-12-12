/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AnonymousPolynomialEvaluationFibers
import Mathlib.Tactic

/-! # Anonymous columns of evaluation codewords

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan describes Reed–Solomon encoding and separates distinct messages using polynomial roots. The unlabeled multiset observations and their identification bound are proved here. -/

open MathlibExt.InformationTheory.AnonymousPolynomialEvaluationFibers
namespace AnonymousPolynomialEvaluationFibersTest
-- Two distinct polynomial messages can have the same evaluation at a single column.
open Polynomial in
example : column ({X, (0 : Polynomial ℚ)} : Multiset (Polynomial ℚ)) 0=({0,0}:Multiset ℚ) := by
  simp [column]
end AnonymousPolynomialEvaluationFibersTest
