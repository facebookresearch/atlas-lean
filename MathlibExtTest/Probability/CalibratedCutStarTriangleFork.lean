/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CalibratedCutStarTriangleFork
import Mathlib.Tactic

/-! # A star or a triangle behind three noisy edge ports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, random cuts, pp. 31–32. Vadhan interprets random binary partitions as cuts. This inverse compares two latent incidence structures under unknown positive readout gains. -/

namespace CutForkTest
open MathlibExt.Probability.CalibratedCutStarTriangleFork

example : (readings true (fun _ ↦ 1) (fun _ ↦ 1)).2 = 4 ∧
    (readings false (fun _ ↦ 1) (fun _ ↦ 1)).2 = -2 := by norm_num [readings]

end CutForkTest
