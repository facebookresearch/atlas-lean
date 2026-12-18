/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.VisibilityOrderedSelectorDecoding
import Mathlib.Tactic

/-! # Visibility-ordered polynomial selector lists

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages by evaluations. The faulty unlabelled selector, ordered visibility guarantee and threshold obstruction are derived here. -/

namespace VisibilityOrderedSelectorDecodingTest
open MathlibExt.InformationTheory.VisibilityOrderedSelectorDecoding

open Polynomial
example : visible {0,1} (fun _ ↦ 0) (fun _ ↦ (0 : ℝ[X])) 1=∅ := by
  classical
  ext x; simp [visible]

end VisibilityOrderedSelectorDecodingTest
