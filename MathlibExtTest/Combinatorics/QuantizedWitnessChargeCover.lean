/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.QuantizedWitnessChargeCover
import Mathlib.Tactic

/-! # Finite menus for approximate witness-count correction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, assignment-witness sampling, pp. 29–30. Vadhan samples assignment-witness pairs. The multiplicity-dependent relative-error menu and its packing certificate are proved here. -/

namespace QuantizedWitnessChargeCoverTest
open MathlibExt.Combinatorics.QuantizedWitnessChargeCover
example : accepts (1/3) 2 (1/3) ∧ accepts (1/3) 4 (1/3) ∧ ¬accepts (1/3) 5 (1/3) := by
  norm_num [accepts]
end QuantizedWitnessChargeCoverTest
