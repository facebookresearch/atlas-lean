/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PriorityMaximumTaggedSourceInverse
import Mathlib.Tactic

/-! # Ordered independent sources observed through a tagged maximum

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent finite samples, pp. 24–25. Vadhan uses independent finite observations. The priority maximum experiment and the descending joint recovery are proved here. -/

open MathlibExt.Probability.PriorityMaximumTaggedSourceInverse
namespace PriorityMaximumTaggedSourceInverseTest
example : tags (1/4) (1/2) 1 1=(3/4,1/8) := by norm_num [tags]
end PriorityMaximumTaggedSourceInverseTest
