/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SymmetricProbeJitterPolynomials
import Mathlib.Tactic

/-! # Unoriented input jitter of polynomial probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan uses finite-field polynomial evaluations. Identification of a common characteristic-zero message and its two opposite probe shifts is proved here. -/

namespace SymmetricProbeJitterPolynomialsTest
open Polynomial MathlibExt.InformationTheory.SymmetricProbeJitterPolynomials
example : agrees (Polynomial.X^2 : ℚ[X]) (Polynomial.X^2) 2 (-2) 3 := by
  right; norm_num
end SymmetricProbeJitterPolynomialsTest
