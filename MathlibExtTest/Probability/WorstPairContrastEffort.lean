/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WorstPairContrastEffort
import Mathlib.Tactic

/-! # Simultaneous precision for pairwise oracle contrasts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates a single oracle average. Here an observer chooses which two independent stratum means to contrast after the effort has been allocated. -/

namespace WorstPairContrastEffortTest
open MathlibExt.Probability.WorstPairContrastEffort

example : bill (fun i : Bool ↦ if i then 9 else 1) (fun i ↦ if i then 3/4 else 1/4) true false = 16 := by norm_num [bill]

end WorstPairContrastEffortTest
