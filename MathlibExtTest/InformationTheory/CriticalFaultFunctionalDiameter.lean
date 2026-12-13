/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CriticalFaultFunctionalDiameter
import Mathlib.Tactic

/-! # Functional error at the critical evaluation radius

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan defines polynomial evaluation codes. The critical-budget functional ambiguity, coefficient constraint and matching corrupted words are derived here. -/

namespace CriticalFaultFunctionalDiameterTest
open MathlibExt.InformationTheory.CriticalFaultFunctionalDiameter

example : fits {0,1,2} 1 (fun x ↦ if x=1 then 7 else x) Polynomial.X := by
  refine ⟨{1},by simp,by simp,?_⟩; intro x _ h; simp_all

end CriticalFaultFunctionalDiameterTest
