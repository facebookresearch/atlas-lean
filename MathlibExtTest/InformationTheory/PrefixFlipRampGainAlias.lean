/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrefixFlipRampGainAlias
import Mathlib.Tactic

/-! # Unknown ramp drift in prefix-flip measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan measures relative distance by the fraction of differing coordinates. The signed increment meter, drift threshold and sharp four-site ambiguity are derived here. -/

namespace PrefixFlipRampGainAliasTest
open MathlibExt.InformationTheory.PrefixFlipRampGainAlias

example : meter false 1 0 0 4≠meter false 2 (-3) 2 4 := by norm_num [meter]

end PrefixFlipRampGainAliasTest
