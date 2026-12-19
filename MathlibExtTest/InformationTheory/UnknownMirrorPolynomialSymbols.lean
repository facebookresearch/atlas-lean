/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnknownMirrorPolynomialSymbols
import Mathlib.Tactic

/-! # Unknown mirror center in mixed evaluation symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan describes polynomial evaluation codes over finite fields. The real-address mirror mixture and its two-moment inverse are derived here. -/

namespace UnknownMirrorPolynomialSymbolsTest
open MathlibExt.InformationTheory.UnknownMirrorPolynomialSymbols

open Polynomial

example : reads (X : ℝ[X]) 1 (1/4) 0=(3/2,3/4) := by norm_num [reads]

end UnknownMirrorPolynomialSymbolsTest
