/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GrossErrorAffineExtrapolation
import Mathlib.Tactic

/-! # Extrapolating affine words through gross errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan describes evaluation words. The combination of gross errors and bounded noise and its extrapolation diameter are derived here. -/

namespace GrossErrorAffineExtrapolationTest
open MathlibExt.InformationTheory.GrossErrorAffineExtrapolation

example : ¬ fits 4 1 0 1 0 (fun _ ↦ 0) := by
  rintro ⟨S,cap,h⟩
  have a : 1∈S := by by_contra z; have k := h 1 (by decide) z; norm_num at k
  have b : 2∈S := by by_contra z; have k := h 2 (by decide) z; norm_num at k
  exact (by have e := Finset.card_le_one.mp cap 1 a 2 b; omega : False)

end GrossErrorAffineExtrapolationTest
