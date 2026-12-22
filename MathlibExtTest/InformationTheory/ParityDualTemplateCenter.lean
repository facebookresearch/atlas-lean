/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ParityDualTemplateCenter
import Mathlib.Tactic

/-! # Dual bounds for a fixed-weight template center

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of differing sites. The count-distance objective with penalties and the sharp parity-dependent subset bound are derived here. -/

namespace ParityDualTemplateCenterTest
open MathlibExt.InformationTheory.ParityDualTemplateCenter

example : bill (fun _ : Bool ↦ 7) (fun _ ↦ -1) (fun i ↦ if i then 5 else 0) 5 true=1 := by
  norm_num [bill]

end ParityDualTemplateCenterTest
