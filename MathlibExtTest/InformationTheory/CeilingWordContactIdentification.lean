/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CeilingWordContactIdentification
import Mathlib.Tactic

/-! # Ceiling contacts for real evaluation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan defines polynomial evaluation words. The clipping experiment and the uniqueness test at the anchor threshold are derived here. -/

namespace CeilingWordContactIdentificationTest
open MathlibExt.InformationTheory.CeilingWordContactIdentification
example : readout (Polynomial.X^2 : Polynomial ℝ) (fun _ ↦ 3) 2 = 3 ∧
    readout Polynomial.X (fun _ ↦ 3) 2 = 2 := by norm_num [readout]
end CeilingWordContactIdentificationTest
