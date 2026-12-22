/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnsignedDoubleMirrorWords
import Mathlib.Tactic

/-! # Squared word contrasts at two unknown mirror centers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan constructs polynomial evaluation words. The unsigned reflected-difference experiment and odd-degree rigidity are derived here. -/

namespace UnsignedDoubleMirrorWordsTest
open MathlibExt.InformationTheory.UnsignedDoubleMirrorWords

example : (mirror (Polynomial.X^3) 2).eval 0= -8 := by norm_num [mirror]

end UnsignedDoubleMirrorWordsTest
