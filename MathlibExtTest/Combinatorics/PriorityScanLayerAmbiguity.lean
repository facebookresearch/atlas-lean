/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PriorityScanLayerAmbiguity
import Mathlib.Tactic

/-! # Size-layer ambiguity of priority scan comparisons

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, DNF witnesses, pp. 29–30. Vadhan designates a first witnessing clause in his union-counting argument. The all-order comparison problem for expected unit scan costs is proved here. -/

namespace PriorityScanLayerAmbiguityTest
open MathlibExt.Combinatorics.PriorityScanLayerAmbiguity
example : bill (fun S : Finset Bool ↦ if true∈S then 0 else 1) [false,true]=1 ∧
    bill (fun S : Finset Bool ↦ if true∈S then 0 else 1) [true,false]=2 := by norm_num [bill]
end PriorityScanLayerAmbiguityTest
