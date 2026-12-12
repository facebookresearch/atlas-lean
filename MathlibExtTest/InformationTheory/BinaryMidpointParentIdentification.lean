/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryMidpointParentIdentification
import Mathlib.Tactic

/-! # Parent identification from all binary Hamming midpoints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and decoding, pp. 133–134. Vadhan measures the fraction of coordinates where words disagree. The set-valued inverse for binary midpoint reports is proved here. -/

namespace BinaryMidpointParentIdentificationTest
open MathlibExt.InformationTheory.BinaryMidpointParentIdentification
example : middle (fun _ : Bool ↦ false) Finset.univ id := by
  unfold middle
  decide
end BinaryMidpointParentIdentificationTest
