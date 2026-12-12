/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RectangularSecretOverlapFloor
import Mathlib.Tactic

/-! # Pairwise rectangular disagreements versus common area

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, two-secret question model, p. 163. Vadhan considers a question answered by either secret. The rectangular disagreement model and the sharp common-area floor are proved here. -/

namespace RectangularSecretOverlapFloorTest
open MathlibExt.InformationTheory.RectangularSecretOverlapFloor

example : span (fun (i : Bool) (_ : Bool) ↦ if i then (1/3:ℝ) else 0)
    (fun i _ ↦ if i then 1 else 2/3) false true false = 1/3 := by norm_num [span]

end RectangularSecretOverlapFloorTest
