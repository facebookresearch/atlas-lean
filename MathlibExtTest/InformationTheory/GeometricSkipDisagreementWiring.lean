/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GeometricSkipDisagreementWiring
import Mathlib.Tactic

/-! # Cyclic disagreement after geometric skipping

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan measures symbol disagreements along aligned words. Here a retained successor replaces the known next coordinate, with a geometric number of skipped sites. -/

namespace GeometricSkipDisagreementWiringTest
open MathlibExt.InformationTheory.GeometricSkipDisagreementWiring

example : update (3/4) 2 3 false 4 = update (3/4) 2 3 true 4 ∧
    update (3/4) 2 3 false 3 ≠ update (3/4) 2 3 true 3 := by norm_num [update]

end GeometricSkipDisagreementWiringTest
