/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourKeyProjectiveTwoToneFolds
import Mathlib.Tactic

/-! # Projective readouts of two-tone folds

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2.4, Construction 5.23, p. 148. Vadhan groups consecutive multiplicative translates into folded symbols. The real positive sparse-word ratio inverse is derived here. -/

namespace FourKeyProjectiveTwoToneFoldsTest
open MathlibExt.InformationTheory.FourKeyProjectiveTwoToneFolds

example : reading 2 1 1 1 0=7/2 := by norm_num [reading]

end FourKeyProjectiveTwoToneFoldsTest
