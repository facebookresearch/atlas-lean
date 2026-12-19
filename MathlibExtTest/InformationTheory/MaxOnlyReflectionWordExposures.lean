/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MaxOnlyReflectionWordExposures
import Mathlib.Tactic

/-! # Recovering reflected words when the lesser symbol is suppressed

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan represents messages by polynomial evaluation. The reflected mate and suppression of the lesser symbol are introduced here. -/

namespace MaxOnlyReflectionWordExposuresTest
open MathlibExt.InformationTheory.MaxOnlyReflectionWordExposures

open Polynomial in
example : let p : ℝ[X] := -(X^2); upper p 1 3 = upper p 2 3 ∧ upper p 1 2 ≠ upper p 2 2 := by
  norm_num [upper]

end MaxOnlyReflectionWordExposuresTest
