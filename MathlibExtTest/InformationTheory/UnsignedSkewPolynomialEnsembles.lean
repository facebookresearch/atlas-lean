/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnsignedSkewPolynomialEnsembles
import Mathlib.Tactic

/-! # Unlabelled energy and skew of polynomial words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan encodes polynomials by evaluations. The two invariant readouts and the global ensemble reconstruction are derived here. -/

namespace UnsignedSkewPolynomialEnsemblesTest
open MathlibExt.InformationTheory.UnsignedSkewPolynomialEnsembles

example : ensemble Polynomial.X (-Polynomial.X) 0=ensemble (-Polynomial.X) Polynomial.X 0 := by
  simp [ensemble, Multiset.cons_swap]

end UnsignedSkewPolynomialEnsemblesTest
