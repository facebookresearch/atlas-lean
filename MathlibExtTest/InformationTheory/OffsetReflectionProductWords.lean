/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OffsetReflectionProductWords
import Mathlib.Tactic

/-! # Overlapping reflection products on evaluation windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2.4, Construction 5.23, p. 148. Vadhan groups symbols indexed by multiplicative evaluation sites. The positive reflection-product observations and their two-gain ambiguity are derived here. -/

namespace OffsetReflectionProductWordsTest
open MathlibExt.InformationTheory.OffsetReflectionProductWords

example : scans 3 (fun i ↦ (2:ℝ)^i) 2 3 1 = (16,48) := by norm_num [scans]

end OffsetReflectionProductWordsTest
