/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ValueOrStepAgreementCapacity
import Mathlib.Tactic

/-! # Alternative value and forward-increment comparisons

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan describes codes built from polynomial evaluations. The two-mode comparison and its exact finite ambiguity capacity are derived here. -/

namespace ValueOrStepAgreementCapacityTest
open MathlibExt.InformationTheory.ValueOrStepAgreementCapacity

example : passes (Polynomial.X*(Polynomial.X-2)) (1/2) := by
  right; norm_num

end ValueOrStepAgreementCapacityTest
